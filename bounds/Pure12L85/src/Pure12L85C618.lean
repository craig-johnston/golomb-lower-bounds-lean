import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206777 : CertTree := (.conflictDup 3 6 8 10)
theorem t206777_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,12,11,14,3,2] [] [] t206777 = true := by
  decide +kernel
def t206776 : CertTree := (.conflictDup 0 3 6 8)
theorem t206776_ok : checkTreeNode 12 85 15 [1,8,14,7,6,4,12,11,0,3,2] [] [] t206776 = true := by
  decide +kernel
def t206775 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206775_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,12,11,0,3,2] [14] [] t206775 = true := by
  decide +kernel
def t206774 : CertTree := (.conflictDup 2 4 8 11)
theorem t206774_ok : checkTreeNode 12 85 15 [1,8,12,7,6,4,0,11,14,3,2] [] [] t206774 = true := by
  decide +kernel
def t206773 : CertTree := (.conflictDup 2 5 6 8)
theorem t206773_ok : checkTreeNode 12 85 15 [1,8,12,7,6,4,14,11,0,3,2] [] [] t206773 = true := by
  decide +kernel
def t206772 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206772_ok : checkTreeNode 12 85 15 [1,8,12,7,6,4,0,11,0,3,2] [14] [] t206772 = true := by
  decide +kernel
def t206771 : CertTree := (.conflictDup 3 6 8 10)
theorem t206771_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,11,12,14,3,2] [] [] t206771 = true := by
  decide +kernel
def t206770 : CertTree := (.conflictDup 0 3 6 8)
theorem t206770_ok : checkTreeNode 12 85 15 [1,8,14,7,6,4,11,12,0,3,2] [] [] t206770 = true := by
  decide +kernel
def t206769 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206769_ok : checkTreeNode 12 85 15 [1,8,0,7,6,4,11,12,0,3,2] [14] [] t206769 = true := by
  decide +kernel
def t206768 : CertTree := (.conflictDup 5 7 8 11)
theorem t206768_ok : checkTreeNode 12 85 15 [1,7,12,11,6,4,14,9,13,3,2] [] [] t206768 = true := by
  decide +kernel
def t206767 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t206767_ok : checkTreeNode 12 85 15 [1,7,12,11,6,4,0,9,13,3,2] [14] [] t206767 = true := by
  decide +kernel
def t206766 : CertTree := (.conflictDup 4 7 8 11)
theorem t206766_ok : checkTreeNode 12 85 15 [1,7,0,12,6,4,9,11,14,3,2] [] [] t206766 = true := by
  decide +kernel
def t206765 : CertTree := (.conflictDup 0 3 3 6)
theorem t206765_ok : checkTreeNode 12 85 15 [1,7,14,12,6,4,9,11,0,3,2] [] [] t206765 = true := by
  decide +kernel
def t206764 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206764_ok : checkTreeNode 12 85 15 [1,7,0,12,6,4,9,11,0,3,2] [14] [] t206764 = true := by
  decide +kernel
def t197810 : CertTree := (.conflictDup 5 7 8 10)
theorem t197810_ok : checkTreeNode 12 85 14 [1,8,0,11,6,4,12,7,13,3,2] [] [] t197810 = true := by
  decide +kernel
def t197809 : CertTree := (.conflictDup 0 3 4 7)
theorem t197809_ok : checkTreeNode 12 85 14 [1,8,13,11,6,4,12,7,0,3,2] [] [] t197809 = true := by
  decide +kernel
def t197808 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197808_ok : checkTreeNode 12 85 14 [1,8,0,11,6,4,12,7,0,3,2] [13] [] t197808 = true := by
  decide +kernel
def t197807 : CertTree := (.conflictDup 3 5 8 11)
theorem t197807_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,7,13,3,2] [] [] t197807 = true := by
  decide +kernel
def t197806 : CertTree := (.conflictDup 0 3 6 8)
theorem t197806_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,13,7,0,3,2] [] [] t197806 = true := by
  decide +kernel
def t197805 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197805_ok : checkTreeNode 12 85 14 [1,8,11,12,6,4,0,7,0,3,2] [13] [] t197805 = true := by
  decide +kernel
def t197804 : CertTree := (.branch false t206775 [(2,t206776),(8,t206777)])
theorem t197804_ok : checkTreeNode 12 85 14 [1,8,0,7,6,4,12,11,0,3,2] [] [] t197804 = true := by
  dsimp only [t197804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206775_ok,t206776_ok,t206777_ok]
  decide +kernel
def t197803 : CertTree := (.branch false t206772 [(6,t206773),(8,t206774)])
theorem t197803_ok : checkTreeNode 12 85 14 [1,8,12,7,6,4,0,11,0,3,2] [] [] t197803 = true := by
  dsimp only [t197803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206772_ok,t206773_ok,t206774_ok]
  decide +kernel
def t197802 : CertTree := (.branch false t206769 [(2,t206770),(8,t206771)])
theorem t197802_ok : checkTreeNode 12 85 14 [1,8,0,7,6,4,11,12,0,3,2] [] [] t197802 = true := by
  dsimp only [t197802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206769_ok,t206770_ok,t206771_ok]
  decide +kernel
def t197801 : CertTree := (.conflictDup 3 5 8 11)
theorem t197801_ok : checkTreeNode 12 85 14 [1,8,7,12,6,4,0,11,13,3,2] [] [] t197801 = true := by
  decide +kernel
def t197800 : CertTree := (.conflictDup 0 4 5 8)
theorem t197800_ok : checkTreeNode 12 85 14 [1,8,7,12,6,4,13,11,0,3,2] [] [] t197800 = true := by
  decide +kernel
def t197799 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197799_ok : checkTreeNode 12 85 14 [1,8,7,12,6,4,0,11,0,3,2] [13] [] t197799 = true := by
  decide +kernel
def t197798 : CertTree := (.conflictDup 4 7 7 10)
theorem t197798_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,13,9,11,3,2] [] [] t197798 = true := by
  decide +kernel
def t197797 : CertTree := (.conflictDup 2 4 7 11)
theorem t197797_ok : checkTreeNode 12 85 14 [1,7,13,12,6,4,0,9,11,3,2] [] [] t197797 = true := by
  decide +kernel
def t197796 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197796_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,0,9,11,3,2] [13] [] t197796 = true := by
  decide +kernel
def t197795 : CertTree := (.conflictDup 3 5 8 11)
theorem t197795_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,11,9,13,3,2] [] [] t197795 = true := by
  decide +kernel
def t197794 : CertTree := (.conflictDup 1 3 6 8)
theorem t197794_ok : checkTreeNode 12 85 14 [1,7,13,12,6,4,11,9,0,3,2] [] [] t197794 = true := by
  decide +kernel
def t197793 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197793_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,11,9,0,3,2] [13] [] t197793 = true := by
  decide +kernel
def t197792 : CertTree := (.branch false t206767 [(6,t206768)])
theorem t197792_ok : checkTreeNode 12 85 14 [1,7,12,11,6,4,0,9,13,3,2] [] [] t197792 = true := by
  dsimp only [t197792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206767_ok,t206768_ok]
  decide +kernel
def t197791 : CertTree := (.conflictDup 3 5 5 7)
theorem t197791_ok : checkTreeNode 12 85 14 [1,7,12,11,6,4,13,9,0,3,2] [] [] t197791 = true := by
  decide +kernel
def t197790 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197790_ok : checkTreeNode 12 85 14 [1,7,12,11,6,4,0,9,0,3,2] [13] [] t197790 = true := by
  decide +kernel
def t197789 : CertTree := (.conflictDup 5 7 8 11)
theorem t197789_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,13,9,12,3,2] [] [] t197789 = true := by
  decide +kernel
def t197788 : CertTree := (.conflictDup 2 4 7 10)
theorem t197788_ok : checkTreeNode 12 85 14 [1,7,11,13,6,4,0,9,12,3,2] [] [] t197788 = true := by
  decide +kernel
def t197787 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t197787_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,0,9,12,3,2] [13] [] t197787 = true := by
  decide +kernel
def t197786 : CertTree := (.conflictDup 1 3 8 11)
theorem t197786_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,12,9,13,3,2] [] [] t197786 = true := by
  decide +kernel
def t197785 : CertTree := (.conflictDup 1 4 4 8)
theorem t197785_ok : checkTreeNode 12 85 14 [1,7,11,13,6,4,12,9,0,3,2] [] [] t197785 = true := by
  decide +kernel
def t197784 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197784_ok : checkTreeNode 12 85 14 [1,7,11,0,6,4,12,9,0,3,2] [13] [] t197784 = true := by
  decide +kernel
def t197783 : CertTree := (.branch false t206764 [(2,t206765),(8,t206766)])
theorem t197783_ok : checkTreeNode 12 85 14 [1,7,0,12,6,4,9,11,0,3,2] [] [] t197783 = true := by
  dsimp only [t197783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206764_ok,t206765_ok,t206766_ok]
  decide +kernel
def t197782 : CertTree := (.conflictDup 5 7 8 10)
theorem t197782_ok : checkTreeNode 12 85 14 [1,7,0,9,6,4,12,11,13,3,2] [] [] t197782 = true := by
  decide +kernel
def t197781 : CertTree := (.conflictDup 2 4 4 7)
theorem t197781_ok : checkTreeNode 12 85 14 [1,7,13,9,6,4,12,11,0,3,2] [] [] t197781 = true := by
  decide +kernel
def t197780 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197780_ok : checkTreeNode 12 85 14 [1,7,0,9,6,4,12,11,0,3,2] [13] [] t197780 = true := by
  decide +kernel
def t197779 : CertTree := (.conflictDup 3 5 8 11)
theorem t197779_ok : checkTreeNode 12 85 14 [1,7,9,12,6,4,0,11,13,3,2] [] [] t197779 = true := by
  decide +kernel
def t197778 : CertTree := (.conflictDup 1 4 5 8)
theorem t197778_ok : checkTreeNode 12 85 14 [1,7,9,12,6,4,13,11,0,3,2] [] [] t197778 = true := by
  decide +kernel
def t197777 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197777_ok : checkTreeNode 12 85 14 [1,7,9,12,6,4,0,11,0,3,2] [13] [] t197777 = true := by
  decide +kernel
def t197776 : CertTree := (.conflictDup 1 3 8 10)
theorem t197776_ok : checkTreeNode 12 85 14 [1,7,9,0,6,4,11,12,13,3,2] [] [] t197776 = true := by
  decide +kernel
def t197775 : CertTree := (.conflictDup 3 6 6 8)
theorem t197775_ok : checkTreeNode 12 85 14 [1,7,9,13,6,4,11,12,0,3,2] [] [] t197775 = true := by
  decide +kernel
def t197774 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197774_ok : checkTreeNode 12 85 14 [1,7,9,0,6,4,11,12,0,3,2] [13] [] t197774 = true := by
  decide +kernel
def t178304 : CertTree := (.conflictDup 5 7 8 11)
theorem t178304_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,12,7,11,3,2] [] [] t178304 = true := by
  decide +kernel
def t178303 : CertTree := (.conflictDup 3 5 7 9)
theorem t178303_ok : checkTreeNode 12 85 13 [1,8,0,12,6,4,0,7,11,3,2] [] [] t178303 = true := by
  decide +kernel
def t178302 : CertTree := (.conflictDup 0 3 7 10)
theorem t178302_ok : checkTreeNode 12 85 13 [1,8,12,0,6,4,0,7,11,3,2] [] [] t178302 = true := by
  decide +kernel
def t178301 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t178301_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,0,7,11,3,2] [12] [] t178301 = true := by
  decide +kernel
def t178300 : CertTree := (.conflictDup 5 7 8 10)
theorem t178300_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,11,7,12,3,2] [] [] t178300 = true := by
  decide +kernel
def t178299 : CertTree := (.conflictDup 3 5 6 8)
theorem t178299_ok : checkTreeNode 12 85 13 [1,8,0,12,6,4,11,7,0,3,2] [] [] t178299 = true := by
  decide +kernel
def t178298 : CertTree := (.conflictDup 0 3 4 7)
theorem t178298_ok : checkTreeNode 12 85 13 [1,8,12,0,6,4,11,7,0,3,2] [] [] t178298 = true := by
  decide +kernel
def t178297 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178297_ok : checkTreeNode 12 85 13 [1,8,0,0,6,4,11,7,0,3,2] [12] [] t178297 = true := by
  decide +kernel
def t178296 : CertTree := (.conflictDup 3 5 8 11)
theorem t178296_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,7,12,3,2] [] [] t178296 = true := by
  decide +kernel
def t178295 : CertTree := (.branch false t197808 [(2,t197809),(8,t197810)])
theorem t178295_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,12,7,0,3,2] [] [] t178295 = true := by
  dsimp only [t178295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197808_ok,t197809_ok,t197810_ok]
  decide +kernel
def t178294 : CertTree := (.conflictDup 0 3 3 6)
theorem t178294_ok : checkTreeNode 12 85 13 [1,8,12,11,6,4,0,7,0,3,2] [] [] t178294 = true := by
  decide +kernel
def t178293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178293_ok : checkTreeNode 12 85 13 [1,8,0,11,6,4,0,7,0,3,2] [12] [] t178293 = true := by
  decide +kernel
def t178292 : CertTree := (.conflictDup 1 3 7 9)
theorem t178292_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,7,12,3,2] [] [] t178292 = true := by
  decide +kernel
def t178291 : CertTree := (.conflictDup 1 3 6 8)
theorem t178291_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,12,7,0,3,2] [] [] t178291 = true := by
  decide +kernel
def t178290 : CertTree := (.branch false t197805 [(6,t197806),(8,t197807)])
theorem t178290_ok : checkTreeNode 12 85 13 [1,8,11,12,6,4,0,7,0,3,2] [] [] t178290 = true := by
  dsimp only [t178290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197805_ok,t197806_ok,t197807_ok]
  decide +kernel
def t178289 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178289_ok : checkTreeNode 12 85 13 [1,8,11,0,6,4,0,7,0,3,2] [12] [] t178289 = true := by
  decide +kernel
def t178288 : CertTree := (.conflictDup 3 6 8 11)
theorem t178288_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,0,11,12,3,2] [] [] t178288 = true := by
  decide +kernel
def t178287 : CertTree := (.advance 3 5 t197804)
theorem t178287_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,12,11,0,3,2] [] [] t178287 = true := by
  dsimp only [t178287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197804_ok]
  decide +kernel
def t178286 : CertTree := (.advance 3 5 t197803)
theorem t178286_ok : checkTreeNode 12 85 13 [1,8,12,7,6,4,0,11,0,3,2] [] [] t178286 = true := by
  dsimp only [t178286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197803_ok]
  decide +kernel
def t178285 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178285_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,0,11,0,3,2] [12] [] t178285 = true := by
  decide +kernel
def t178284 : CertTree := (.conflictDup 3 6 8 11)
theorem t178284_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,11,0,12,3,2] [] [] t178284 = true := by
  decide +kernel
def t178283 : CertTree := (.advance 3 5 t197802)
theorem t178283_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,11,12,0,3,2] [] [] t178283 = true := by
  dsimp only [t178283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197802_ok]
  decide +kernel
def t178282 : CertTree := (.conflictDup 0 3 4 7)
theorem t178282_ok : checkTreeNode 12 85 13 [1,8,12,7,6,4,11,0,0,3,2] [] [] t178282 = true := by
  decide +kernel
def t178281 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178281_ok : checkTreeNode 12 85 13 [1,8,0,7,6,4,11,0,0,3,2] [12] [] t178281 = true := by
  decide +kernel
def t178280 : CertTree := (.conflictDup 1 3 8 10)
theorem t178280_ok : checkTreeNode 12 85 13 [1,8,7,0,6,4,0,11,12,3,2] [] [] t178280 = true := by
  decide +kernel
def t178279 : CertTree := (.conflictDup 0 3 5 7)
theorem t178279_ok : checkTreeNode 12 85 13 [1,8,7,0,6,4,12,11,0,3,2] [] [] t178279 = true := by
  decide +kernel
def t178278 : CertTree := (.branch false t197799 [(6,t197800),(8,t197801)])
theorem t178278_ok : checkTreeNode 12 85 13 [1,8,7,12,6,4,0,11,0,3,2] [] [] t178278 = true := by
  dsimp only [t178278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197799_ok,t197800_ok,t197801_ok]
  decide +kernel
def t178277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178277_ok : checkTreeNode 12 85 13 [1,8,7,0,6,4,0,11,0,3,2] [12] [] t178277 = true := by
  decide +kernel
def t178276 : CertTree := (.conflictDup 5 7 8 11)
theorem t178276_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,12,9,11,3,2] [] [] t178276 = true := by
  decide +kernel
def t178275 : CertTree := (.branch false t197796 [(2,t197797),(6,t197798)])
theorem t178275_ok : checkTreeNode 12 85 13 [1,7,0,12,6,4,0,9,11,3,2] [] [] t178275 = true := by
  dsimp only [t178275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197796_ok,t197797_ok,t197798_ok]
  decide +kernel
def t178274 : CertTree := (.conflictDup 0 3 7 9)
theorem t178274_ok : checkTreeNode 12 85 13 [1,7,12,0,6,4,0,9,11,3,2] [] [] t178274 = true := by
  decide +kernel
def t178273 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t178273_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,0,9,11,3,2] [12] [] t178273 = true := by
  decide +kernel
def t178272 : CertTree := (.conflictDup 5 7 8 10)
theorem t178272_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,11,9,12,3,2] [] [] t178272 = true := by
  decide +kernel
def t178271 : CertTree := (.branch false t197793 [(2,t197794),(8,t197795)])
theorem t178271_ok : checkTreeNode 12 85 13 [1,7,0,12,6,4,11,9,0,3,2] [] [] t178271 = true := by
  dsimp only [t178271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197793_ok,t197794_ok,t197795_ok]
  decide +kernel
def t178270 : CertTree := (.conflictDup 0 3 6 8)
theorem t178270_ok : checkTreeNode 12 85 13 [1,7,12,0,6,4,11,9,0,3,2] [] [] t178270 = true := by
  decide +kernel
def t178269 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178269_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,11,9,0,3,2] [12] [] t178269 = true := by
  decide +kernel
def t178268 : CertTree := (.conflictDup 3 5 8 11)
theorem t178268_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,0,9,12,3,2] [] [] t178268 = true := by
  decide +kernel
def t178267 : CertTree := (.conflictDup 3 6 6 8)
theorem t178267_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,12,9,0,3,2] [] [] t178267 = true := by
  decide +kernel
def t178266 : CertTree := (.branch false t197790 [(6,t197791),(8,t197792)])
theorem t178266_ok : checkTreeNode 12 85 13 [1,7,12,11,6,4,0,9,0,3,2] [] [] t178266 = true := by
  dsimp only [t178266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197790_ok,t197791_ok,t197792_ok]
  decide +kernel
def t178265 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178265_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,0,9,0,3,2] [12] [] t178265 = true := by
  decide +kernel
def t178264 : CertTree := (.branch false t197787 [(3,t197788),(6,t197789)])
theorem t178264_ok : checkTreeNode 12 85 13 [1,7,11,0,6,4,0,9,12,3,2] [] [] t178264 = true := by
  dsimp only [t178264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197787_ok,t197788_ok,t197789_ok]
  decide +kernel
def t178263 : CertTree := (.branch false t197784 [(3,t197785),(8,t197786)])
theorem t178263_ok : checkTreeNode 12 85 13 [1,7,11,0,6,4,12,9,0,3,2] [] [] t178263 = true := by
  dsimp only [t178263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197784_ok,t197785_ok,t197786_ok]
  decide +kernel
def t178262 : CertTree := (.conflictDup 1 3 3 5)
theorem t178262_ok : checkTreeNode 12 85 13 [1,7,11,12,6,4,0,9,0,3,2] [] [] t178262 = true := by
  decide +kernel
def t178261 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178261_ok : checkTreeNode 12 85 13 [1,7,11,0,6,4,0,9,0,3,2] [12] [] t178261 = true := by
  decide +kernel
def t178260 : CertTree := (.dual 1 [(1,p 0x1218c6)] [])
theorem t178260_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,9,11,12,3,2] [] [] t178260 = true := by
  decide +kernel
def t178259 : CertTree := (.advance 5 7 t197783)
theorem t178259_ok : checkTreeNode 12 85 13 [1,7,0,12,6,4,9,11,0,3,2] [] [] t178259 = true := by
  dsimp only [t178259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197783_ok]
  decide +kernel
def t178258 : CertTree := (.conflictDup 0 3 6 8)
theorem t178258_ok : checkTreeNode 12 85 13 [1,7,12,0,6,4,9,11,0,3,2] [] [] t178258 = true := by
  decide +kernel
def t178257 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178257_ok : checkTreeNode 12 85 13 [1,7,0,0,6,4,9,11,0,3,2] [12] [] t178257 = true := by
  decide +kernel
def t178256 : CertTree := (.conflictDup 3 5 8 11)
theorem t178256_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,9,0,12,3,2] [] [] t178256 = true := by
  decide +kernel
def t178255 : CertTree := (.conflictDup 3 6 6 8)
theorem t178255_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,9,12,0,3,2] [] [] t178255 = true := by
  decide +kernel
def t178254 : CertTree := (.conflictDup 1 3 4 7)
theorem t178254_ok : checkTreeNode 12 85 13 [1,7,12,11,6,4,9,0,0,3,2] [] [] t178254 = true := by
  decide +kernel
def t178253 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t178253_ok : checkTreeNode 12 85 13 [1,7,0,11,6,4,9,0,0,3,2] [12] [] t178253 = true := by
  decide +kernel
def t178252 : CertTree := (.conflictDup 3 5 8 10)
theorem t178252_ok : checkTreeNode 12 85 13 [1,7,0,9,6,4,0,11,12,3,2] [] [] t178252 = true := by
  decide +kernel
def t178251 : CertTree := (.branch false t197780 [(2,t197781),(8,t197782)])
theorem t178251_ok : checkTreeNode 12 85 13 [1,7,0,9,6,4,12,11,0,3,2] [] [] t178251 = true := by
  dsimp only [t178251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197780_ok,t197781_ok,t197782_ok]
  decide +kernel
def t178250 : CertTree := (.conflictDup 1 3 3 6)
theorem t178250_ok : checkTreeNode 12 85 13 [1,7,12,9,6,4,0,11,0,3,2] [] [] t178250 = true := by
  decide +kernel
def t178249 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178249_ok : checkTreeNode 12 85 13 [1,7,0,9,6,4,0,11,0,3,2] [12] [] t178249 = true := by
  decide +kernel
def t178248 : CertTree := (.conflictDup 0 3 8 11)
theorem t178248_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,0,11,12,3,2] [] [] t178248 = true := by
  decide +kernel
def t178247 : CertTree := (.conflictDup 1 3 5 7)
theorem t178247_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,12,11,0,3,2] [] [] t178247 = true := by
  decide +kernel
def t178246 : CertTree := (.branch false t197777 [(6,t197778),(8,t197779)])
theorem t178246_ok : checkTreeNode 12 85 13 [1,7,9,12,6,4,0,11,0,3,2] [] [] t178246 = true := by
  dsimp only [t178246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197777_ok,t197778_ok,t197779_ok]
  decide +kernel
def t178245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178245_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,0,11,0,3,2] [12] [] t178245 = true := by
  decide +kernel
def t178244 : CertTree := (.conflictDup 0 3 8 11)
theorem t178244_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,11,0,12,3,2] [] [] t178244 = true := by
  decide +kernel
def t178243 : CertTree := (.branch false t197774 [(3,t197775),(8,t197776)])
theorem t178243_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,11,12,0,3,2] [] [] t178243 = true := by
  dsimp only [t178243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197774_ok,t197775_ok,t197776_ok]
  decide +kernel
def t178242 : CertTree := (.conflictDup 2 4 4 7)
theorem t178242_ok : checkTreeNode 12 85 13 [1,7,9,12,6,4,11,0,0,3,2] [] [] t178242 = true := by
  decide +kernel
def t178241 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t178241_ok : checkTreeNode 12 85 13 [1,7,9,0,6,4,11,0,0,3,2] [12] [] t178241 = true := by
  decide +kernel
def t145604 : CertTree := (.conflictDup 6 8 8 11)
theorem t145604_ok : checkTreeNode 12 85 12 [1,0,8,0,6,4,9,7,11,3,2] [] [] t145604 = true := by
  decide +kernel
def t145603 : CertTree := (.conflictDup 2 4 4 7)
theorem t145603_ok : checkTreeNode 12 85 12 [1,0,8,11,6,4,9,7,0,3,2] [] [] t145603 = true := by
  decide +kernel
def t145602 : CertTree := (.conflictDup 0 3 5 8)
theorem t145602_ok : checkTreeNode 12 85 12 [1,11,8,0,6,4,9,7,0,3,2] [] [] t145602 = true := by
  decide +kernel
def t145601 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t145601_ok : checkTreeNode 12 85 12 [1,0,8,0,6,4,9,7,0,3,2] [11] [] t145601 = true := by
  decide +kernel
def t145600 : CertTree := (.branch false t178301 [(2,t178302),(3,t178303),(6,t178304)])
theorem t145600_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,7,11,3,2] [] [] t145600 = true := by
  dsimp only [t145600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178301_ok,t178302_ok,t178303_ok,t178304_ok]
  decide +kernel
def t145599 : CertTree := (.branch false t178297 [(2,t178298),(3,t178299),(8,t178300)])
theorem t145599_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,11,7,0,3,2] [] [] t145599 = true := by
  dsimp only [t145599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178297_ok,t178298_ok,t178299_ok,t178300_ok]
  decide +kernel
def t145598 : CertTree := (.branch false t178293 [(2,t178294),(6,t178295),(8,t178296)])
theorem t145598_ok : checkTreeNode 12 85 12 [1,8,0,11,6,4,0,7,0,3,2] [] [] t145598 = true := by
  dsimp only [t145598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178293_ok,t178294_ok,t178295_ok,t178296_ok]
  decide +kernel
def t145597 : CertTree := (.branch false t178289 [(3,t178290),(6,t178291),(8,t178292)])
theorem t145597_ok : checkTreeNode 12 85 12 [1,8,11,0,6,4,0,7,0,3,2] [] [] t145597 = true := by
  dsimp only [t145597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178289_ok,t178290_ok,t178291_ok,t178292_ok]
  decide +kernel
def t145596 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t145596_ok : checkTreeNode 12 85 12 [1,8,0,0,6,4,0,7,0,3,2] [11] [] t145596 = true := by
  decide +kernel
def t145595 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t145595_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,0,0,11,3,2] [] [] t145595 = true := by
  decide +kernel
def t145594 : CertTree := (.branch false t178285 [(2,t178286),(6,t178287),(8,t178288)])
theorem t145594_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,0,11,0,3,2] [] [] t145594 = true := by
  dsimp only [t145594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178285_ok,t178286_ok,t178287_ok,t178288_ok]
  decide +kernel
def t145593 : CertTree := (.branch false t178281 [(2,t178282),(7,t178283),(8,t178284)])
theorem t145593_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,11,0,0,3,2] [] [] t145593 = true := by
  dsimp only [t145593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178281_ok,t178282_ok,t178283_ok,t178284_ok]
  decide +kernel
def t145592 : CertTree := (.dual 10000 [(741,p 0xbae890730839439c8),(740,p 0x5d744839839ca),(371,p 0x5d13c739839ca)] [])
theorem t145592_ok : checkTreeNode 12 85 12 [1,8,11,7,6,4,0,0,0,3,2] [] [] t145592 = true := by
  decide +kernel
def t145591 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t145591_ok : checkTreeNode 12 85 12 [1,8,0,7,6,4,0,0,0,3,2] [11] [] t145591 = true := by
  decide +kernel
def t145590 : CertTree := (.conflictDup 4 7 7 9)
theorem t145590_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,9,8,11,3,2] [] [] t145590 = true := by
  decide +kernel
def t145589 : CertTree := (.conflictDup 3 5 6 8)
theorem t145589_ok : checkTreeNode 12 85 12 [1,0,7,11,6,4,9,8,0,3,2] [] [] t145589 = true := by
  decide +kernel
def t145588 : CertTree := (.conflictDup 0 3 4 7)
theorem t145588_ok : checkTreeNode 12 85 12 [1,11,7,0,6,4,9,8,0,3,2] [] [] t145588 = true := by
  decide +kernel
def t145587 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t145587_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,9,8,0,3,2] [11] [] t145587 = true := by
  decide +kernel
def t145586 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t145586_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,8,9,11,3,2] [] [] t145586 = true := by
  decide +kernel
def t145585 : CertTree := (.conflictDup 3 5 6 8)
theorem t145585_ok : checkTreeNode 12 85 12 [1,0,7,11,6,4,8,9,0,3,2] [] [] t145585 = true := by
  decide +kernel
def t145584 : CertTree := (.conflictDup 0 2 5 7)
theorem t145584_ok : checkTreeNode 12 85 12 [1,11,7,0,6,4,8,9,0,3,2] [] [] t145584 = true := by
  decide +kernel
def t145583 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t145583_ok : checkTreeNode 12 85 12 [1,0,7,0,6,4,8,9,0,3,2] [11] [] t145583 = true := by
  decide +kernel
def t145582 : CertTree := (.conflictDup 0 3 8 11)
theorem t145582_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,0,0,11,3,2] [] [] t145582 = true := by
  decide +kernel
def t145581 : CertTree := (.branch false t178277 [(3,t178278),(6,t178279),(8,t178280)])
theorem t145581_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,0,11,0,3,2] [] [] t145581 = true := by
  dsimp only [t145581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178277_ok,t178278_ok,t178279_ok,t178280_ok]
  decide +kernel
def t145580 : CertTree := (.conflictDup 1 3 5 7)
theorem t145580_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,11,0,0,3,2] [] [] t145580 = true := by
  decide +kernel
def t145579 : CertTree := (.dual 10000 [(741,p 0xbae890730839439c8),(740,p 0x5d744839839ca),(371,p 0x5d13c739839ca)] [])
theorem t145579_ok : checkTreeNode 12 85 12 [1,8,7,11,6,4,0,0,0,3,2] [] [] t145579 = true := by
  decide +kernel
def t145578 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t145578_ok : checkTreeNode 12 85 12 [1,8,7,0,6,4,0,0,0,3,2] [11] [] t145578 = true := by
  decide +kernel
def t145577 : CertTree := (.branch false t178273 [(2,t178274),(3,t178275),(6,t178276)])
theorem t145577_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,0,9,11,3,2] [] [] t145577 = true := by
  dsimp only [t145577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178273_ok,t178274_ok,t178275_ok,t178276_ok]
  decide +kernel
def t145576 : CertTree := (.branch false t178269 [(2,t178270),(3,t178271),(8,t178272)])
theorem t145576_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,11,9,0,3,2] [] [] t145576 = true := by
  dsimp only [t145576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178269_ok,t178270_ok,t178271_ok,t178272_ok]
  decide +kernel
def t145575 : CertTree := (.branch false t178265 [(2,t178266),(6,t178267),(8,t178268)])
theorem t145575_ok : checkTreeNode 12 85 12 [1,7,0,11,6,4,0,9,0,3,2] [] [] t145575 = true := by
  dsimp only [t145575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178265_ok,t178266_ok,t178267_ok,t178268_ok]
  decide +kernel
def t145574 : CertTree := (.branch false t178261 [(3,t178262),(6,t178263),(8,t178264)])
theorem t145574_ok : checkTreeNode 12 85 12 [1,7,11,0,6,4,0,9,0,3,2] [] [] t145574 = true := by
  dsimp only [t145574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178261_ok,t178262_ok,t178263_ok,t178264_ok]
  decide +kernel
def t145573 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t145573_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,0,9,0,3,2] [11] [] t145573 = true := by
  decide +kernel
def t145572 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t145572_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,9,0,11,3,2] [] [] t145572 = true := by
  decide +kernel
def t145571 : CertTree := (.branch false t178257 [(2,t178258),(3,t178259),(8,t178260)])
theorem t145571_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,9,11,0,3,2] [] [] t145571 = true := by
  dsimp only [t145571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178257_ok,t178258_ok,t178259_ok,t178260_ok]
  decide +kernel
def t145570 : CertTree := (.branch false t178253 [(2,t178254),(7,t178255),(8,t178256)])
theorem t145570_ok : checkTreeNode 12 85 12 [1,7,0,11,6,4,9,0,0,3,2] [] [] t145570 = true := by
  dsimp only [t145570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178253_ok,t178254_ok,t178255_ok,t178256_ok]
  decide +kernel
def t145569 : CertTree := (.conflictDup 0 3 4 7)
theorem t145569_ok : checkTreeNode 12 85 12 [1,7,11,0,6,4,9,0,0,3,2] [] [] t145569 = true := by
  decide +kernel
def t145568 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t145568_ok : checkTreeNode 12 85 12 [1,7,0,0,6,4,9,0,0,3,2] [11] [] t145568 = true := by
  decide +kernel
def t145567 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t145567_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,0,0,11,3,2] [] [] t145567 = true := by
  decide +kernel
def t145566 : CertTree := (.branch false t178249 [(2,t178250),(6,t178251),(8,t178252)])
theorem t145566_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,0,11,0,3,2] [] [] t145566 = true := by
  dsimp only [t145566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178249_ok,t178250_ok,t178251_ok,t178252_ok]
  decide +kernel
def t145565 : CertTree := (.conflictDup 3 5 5 7)
theorem t145565_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,11,0,0,3,2] [] [] t145565 = true := by
  decide +kernel
def t145564 : CertTree := (.conflictDup 0 3 3 6)
theorem t145564_ok : checkTreeNode 12 85 12 [1,7,11,9,6,4,0,0,0,3,2] [] [] t145564 = true := by
  decide +kernel
def t145563 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t145563_ok : checkTreeNode 12 85 12 [1,7,0,9,6,4,0,0,0,3,2] [11] [] t145563 = true := by
  decide +kernel
def t145562 : CertTree := (.conflictDup 1 3 8 11)
theorem t145562_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,0,0,11,3,2] [] [] t145562 = true := by
  decide +kernel
def t145561 : CertTree := (.branch false t178245 [(3,t178246),(6,t178247),(8,t178248)])
theorem t145561_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,0,11,0,3,2] [] [] t145561 = true := by
  dsimp only [t145561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178245_ok,t178246_ok,t178247_ok,t178248_ok]
  decide +kernel
def t145560 : CertTree := (.branch false t178241 [(3,t178242),(7,t178243),(8,t178244)])
theorem t145560_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,11,0,0,3,2] [] [] t145560 = true := by
  dsimp only [t145560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178241_ok,t178242_ok,t178243_ok,t178244_ok]
  decide +kernel
def t145559 : CertTree := (.conflictDup 0 3 3 5)
theorem t145559_ok : checkTreeNode 12 85 12 [1,7,9,11,6,4,0,0,0,3,2] [] [] t145559 = true := by
  decide +kernel
def t145558 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t145558_ok : checkTreeNode 12 85 12 [1,7,9,0,6,4,0,0,0,3,2] [11] [] t145558 = true := by
  decide +kernel
def t106109 : CertTree := (.branch false t145601 [(1,t145602),(3,t145603),(8,t145604)])
theorem t106109_ok : checkTreeNode 12 85 11 [1,0,8,0,6,4,9,7,0,3,2] [] [] t106109 = true := by
  dsimp only [t106109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145601_ok,t145602_ok,t145603_ok,t145604_ok]
  decide +kernel
def t106108 : CertTree := (.branch false t145596 [(2,t145597),(3,t145598),(6,t145599),(8,t145600)])
theorem t106108_ok : checkTreeNode 12 85 11 [1,8,0,0,6,4,0,7,0,3,2] [] [] t106108 = true := by
  dsimp only [t106108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145596_ok,t145597_ok,t145598_ok,t145599_ok,t145600_ok]
  decide +kernel
def t106107 : CertTree := (.branch false t145591 [(2,t145592),(6,t145593),(7,t145594),(8,t145595)])
theorem t106107_ok : checkTreeNode 12 85 11 [1,8,0,7,6,4,0,0,0,3,2] [] [] t106107 = true := by
  dsimp only [t106107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145591_ok,t145592_ok,t145593_ok,t145594_ok,t145595_ok]
  decide +kernel
def t106106 : CertTree := (.branch false t145587 [(1,t145588),(3,t145589),(8,t145590)])
theorem t106106_ok : checkTreeNode 12 85 11 [1,0,7,0,6,4,9,8,0,3,2] [] [] t106106 = true := by
  dsimp only [t106106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145587_ok,t145588_ok,t145589_ok,t145590_ok]
  decide +kernel
def t106105 : CertTree := (.branch false t145583 [(1,t145584),(3,t145585),(8,t145586)])
theorem t106105_ok : checkTreeNode 12 85 11 [1,0,7,0,6,4,8,9,0,3,2] [] [] t106105 = true := by
  dsimp only [t106105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145583_ok,t145584_ok,t145585_ok,t145586_ok]
  decide +kernel
def t106104 : CertTree := (.branch false t145578 [(3,t145579),(6,t145580),(7,t145581),(8,t145582)])
theorem t106104_ok : checkTreeNode 12 85 11 [1,8,7,0,6,4,0,0,0,3,2] [] [] t106104 = true := by
  dsimp only [t106104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145578_ok,t145579_ok,t145580_ok,t145581_ok,t145582_ok]
  decide +kernel
def t106103 : CertTree := (.branch false t145573 [(2,t145574),(3,t145575),(6,t145576),(8,t145577)])
theorem t106103_ok : checkTreeNode 12 85 11 [1,7,0,0,6,4,0,9,0,3,2] [] [] t106103 = true := by
  dsimp only [t106103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145573_ok,t145574_ok,t145575_ok,t145576_ok,t145577_ok]
  decide +kernel
def t106102 : CertTree := (.branch false t145568 [(2,t145569),(3,t145570),(7,t145571),(8,t145572)])
theorem t106102_ok : checkTreeNode 12 85 11 [1,7,0,0,6,4,9,0,0,3,2] [] [] t106102 = true := by
  dsimp only [t106102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145568_ok,t145569_ok,t145570_ok,t145571_ok,t145572_ok]
  decide +kernel
def t106101 : CertTree := (.branch false t145563 [(2,t145564),(6,t145565),(7,t145566),(8,t145567)])
theorem t106101_ok : checkTreeNode 12 85 11 [1,7,0,9,6,4,0,0,0,3,2] [] [] t106101 = true := by
  dsimp only [t106101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145563_ok,t145564_ok,t145565_ok,t145566_ok,t145567_ok]
  decide +kernel
def t106100 : CertTree := (.branch false t145558 [(3,t145559),(6,t145560),(7,t145561),(8,t145562)])
theorem t106100_ok : checkTreeNode 12 85 11 [1,7,9,0,6,4,0,0,0,3,2] [] [] t106100 = true := by
  dsimp only [t106100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145558_ok,t145559_ok,t145560_ok,t145561_ok,t145562_ok]
  decide +kernel
def t68190 : CertTree := (.conflictDup 3 5 8 11)
theorem t68190_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,0,7,9,3,2] [] [] t68190 = true := by
  decide +kernel
def t68189 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68189_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,9,7,0,3,2] [] [] t68189 = true := by
  decide +kernel
def t68188 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68188_ok : checkTreeNode 12 85 10 [1,0,9,8,6,4,0,7,0,3,2] [] [] t68188 = true := by
  decide +kernel
def t68187 : CertTree := (.conflictDup 0 2 4 6)
theorem t68187_ok : checkTreeNode 12 85 10 [1,9,0,8,6,4,0,7,0,3,2] [] [] t68187 = true := by
  decide +kernel
def t68186 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68186_ok : checkTreeNode 12 85 10 [1,0,0,8,6,4,0,7,0,3,2] [9] [] t68186 = true := by
  decide +kernel
def t68185 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t68185_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,0,7,9,3,2] [] [] t68185 = true := by
  decide +kernel
def t68184 : CertTree := (.advance 4 6 t106109)
theorem t68184_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,9,7,0,3,2] [] [] t68184 = true := by
  dsimp only [t68184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106109_ok]
  decide +kernel
def t68183 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68183_ok : checkTreeNode 12 85 10 [1,0,8,9,6,4,0,7,0,3,2] [] [] t68183 = true := by
  decide +kernel
def t68182 : CertTree := (.conflictDup 0 2 4 6)
theorem t68182_ok : checkTreeNode 12 85 10 [1,9,8,0,6,4,0,7,0,3,2] [] [] t68182 = true := by
  decide +kernel
def t68181 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68181_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,0,7,0,3,2] [9] [] t68181 = true := by
  decide +kernel
def t68180 : CertTree := (.advance 4 6 t106108)
theorem t68180_ok : checkTreeNode 12 85 10 [1,8,0,0,6,4,0,7,0,3,2] [] [] t68180 = true := by
  dsimp only [t68180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106108_ok]
  decide +kernel
def t68179 : CertTree := (.dual 10006 [(556,p 0x2e5a0e2d0612828f1c83162882),(555,p 0x421014840a1082),(1667,p 0x421010840a1082),(555,p 0x10840a1082)] [])
theorem t68179_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,7,0,9,3,2] [] [] t68179 = true := by
  decide +kernel
def t68178 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t68178_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,7,9,0,3,2] [] [] t68178 = true := by
  decide +kernel
def t68177 : CertTree := (.conflictDup 2 4 4 7)
theorem t68177_ok : checkTreeNode 12 85 10 [1,0,8,9,6,4,7,0,0,3,2] [] [] t68177 = true := by
  decide +kernel
def t68176 : CertTree := (.conflictDup 1 3 4 7)
theorem t68176_ok : checkTreeNode 12 85 10 [1,9,8,0,6,4,7,0,0,3,2] [] [] t68176 = true := by
  decide +kernel
def t68175 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68175_ok : checkTreeNode 12 85 10 [1,0,8,0,6,4,7,0,0,3,2] [9] [] t68175 = true := by
  decide +kernel
def t68174 : CertTree := (.conflictDup 3 6 7 9)
theorem t68174_ok : checkTreeNode 12 85 10 [1,0,0,7,6,4,0,8,9,3,2] [] [] t68174 = true := by
  decide +kernel
def t68173 : CertTree := (.conflictDup 3 6 6 8)
theorem t68173_ok : checkTreeNode 12 85 10 [1,0,0,7,6,4,9,8,0,3,2] [] [] t68173 = true := by
  decide +kernel
def t68172 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t68172_ok : checkTreeNode 12 85 10 [1,0,9,7,6,4,0,8,0,3,2] [] [] t68172 = true := by
  decide +kernel
def t68171 : CertTree := (.conflictDup 0 2 4 6)
theorem t68171_ok : checkTreeNode 12 85 10 [1,9,0,7,6,4,0,8,0,3,2] [] [] t68171 = true := by
  decide +kernel
def t68170 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68170_ok : checkTreeNode 12 85 10 [1,0,0,7,6,4,0,8,0,3,2] [9] [] t68170 = true := by
  decide +kernel
def t68169 : CertTree := (.advance 4 6 t106107)
theorem t68169_ok : checkTreeNode 12 85 10 [1,8,0,7,6,4,0,0,0,3,2] [] [] t68169 = true := by
  dsimp only [t68169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106107_ok]
  decide +kernel
def t68168 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t68168_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,9,8,3,2] [] [] t68168 = true := by
  decide +kernel
def t68167 : CertTree := (.conflictDup 5 7 8 11)
theorem t68167_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,9,0,8,3,2] [] [] t68167 = true := by
  decide +kernel
def t68166 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(833,p 0x99e39cc1ce50e1882),(833,p 0x39ce)] [])
theorem t68166_ok : checkTreeNode 12 85 10 [1,0,7,9,6,4,0,0,8,3,2] [] [] t68166 = true := by
  decide +kernel
def t68165 : CertTree := (.conflictDup 0 2 4 6)
theorem t68165_ok : checkTreeNode 12 85 10 [1,9,7,0,6,4,0,0,8,3,2] [] [] t68165 = true := by
  decide +kernel
def t68164 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t68164_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,0,8,3,2] [9] [] t68164 = true := by
  decide +kernel
def t68163 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t68163_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,8,9,3,2] [] [] t68163 = true := by
  decide +kernel
def t68162 : CertTree := (.advance 4 6 t106106)
theorem t68162_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,9,8,0,3,2] [] [] t68162 = true := by
  dsimp only [t68162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106106_ok]
  decide +kernel
def t68161 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t68161_ok : checkTreeNode 12 85 10 [1,0,7,9,6,4,0,8,0,3,2] [] [] t68161 = true := by
  decide +kernel
def t68160 : CertTree := (.conflictDup 0 2 4 6)
theorem t68160_ok : checkTreeNode 12 85 10 [1,9,7,0,6,4,0,8,0,3,2] [] [] t68160 = true := by
  decide +kernel
def t68159 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68159_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,0,8,0,3,2] [9] [] t68159 = true := by
  decide +kernel
def t68158 : CertTree := (.conflictDup 5 7 8 10)
theorem t68158_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,8,0,9,3,2] [] [] t68158 = true := by
  decide +kernel
def t68157 : CertTree := (.advance 4 6 t106105)
theorem t68157_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,8,9,0,3,2] [] [] t68157 = true := by
  dsimp only [t68157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106105_ok]
  decide +kernel
def t68156 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t68156_ok : checkTreeNode 12 85 10 [1,0,7,9,6,4,8,0,0,3,2] [] [] t68156 = true := by
  decide +kernel
def t68155 : CertTree := (.conflictDup 0 2 4 6)
theorem t68155_ok : checkTreeNode 12 85 10 [1,9,7,0,6,4,8,0,0,3,2] [] [] t68155 = true := by
  decide +kernel
def t68154 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68154_ok : checkTreeNode 12 85 10 [1,0,7,0,6,4,8,0,0,3,2] [9] [] t68154 = true := by
  decide +kernel
def t68153 : CertTree := (.advance 4 6 t106104)
theorem t68153_ok : checkTreeNode 12 85 10 [1,8,7,0,6,4,0,0,0,3,2] [] [] t68153 = true := by
  dsimp only [t68153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106104_ok]
  decide +kernel
def t68152 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t68152_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,0,0,9,3,2] [] [] t68152 = true := by
  decide +kernel
def t68151 : CertTree := (.advance 4 6 t106103)
theorem t68151_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,0,9,0,3,2] [] [] t68151 = true := by
  dsimp only [t68151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106103_ok]
  decide +kernel
def t68150 : CertTree := (.advance 4 6 t106102)
theorem t68150_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,9,0,0,3,2] [] [] t68150 = true := by
  dsimp only [t68150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106102_ok]
  decide +kernel
def t68149 : CertTree := (.advance 4 6 t106101)
theorem t68149_ok : checkTreeNode 12 85 10 [1,7,0,9,6,4,0,0,0,3,2] [] [] t68149 = true := by
  dsimp only [t68149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106101_ok]
  decide +kernel
def t68148 : CertTree := (.advance 4 6 t106100)
theorem t68148_ok : checkTreeNode 12 85 10 [1,7,9,0,6,4,0,0,0,3,2] [] [] t68148 = true := by
  dsimp only [t68148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106100_ok]
  decide +kernel
def t68147 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t68147_ok : checkTreeNode 12 85 10 [1,7,0,0,6,4,0,0,0,3,2] [9] [] t68147 = true := by
  decide +kernel
def t36625 : CertTree := (.dual 4 [(1,p 0x2239cc1ce51a48e1882)] [])
theorem t36625_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,7,8,3,2] [] [] t36625 = true := by
  decide +kernel
def t36624 : CertTree := (.dual 10004 [(556,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x172d281a48e1882),(556,p 0x1238a1082),(1111,p 0x38a1082)] [])
theorem t36624_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,8,7,0,3,2] [] [] t36624 = true := by
  decide +kernel
def t36623 : CertTree := (.branch false t68186 [(1,t68187),(2,t68188),(6,t68189),(8,t68190)])
theorem t36623_ok : checkTreeNode 12 85 9 [1,0,0,8,6,4,0,7,0,3,2] [] [] t36623 = true := by
  dsimp only [t36623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68186_ok,t68187_ok,t68188_ok,t68189_ok,t68190_ok]
  decide +kernel
def t36622 : CertTree := (.branch false t68181 [(1,t68182),(3,t68183),(6,t68184),(8,t68185)])
theorem t36622_ok : checkTreeNode 12 85 9 [1,0,8,0,6,4,0,7,0,3,2] [] [] t36622 = true := by
  dsimp only [t36622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68181_ok,t68182_ok,t68183_ok,t68184_ok,t68185_ok]
  decide +kernel
def t36621 : CertTree := (.advance 0 2 t68180)
theorem t36621_ok : checkTreeNode 12 85 9 [1,8,0,0,6,4,0,7,0,3,2] [] [] t36621 = true := by
  dsimp only [t36621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68180_ok]
  decide +kernel
def t36620 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t36620_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,0,7,0,3,2] [8] [] t36620 = true := by
  decide +kernel
def t36619 : CertTree := (.conflictDup 5 7 8 10)
theorem t36619_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,7,0,8,3,2] [] [] t36619 = true := by
  decide +kernel
def t36618 : CertTree := (.dual 10005 [(667,p 0xb96940b49c5a4c2d252279a3082),(1333,p 0x38a1082),(333,p 0xa1082)] [])
theorem t36618_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,7,8,0,3,2] [] [] t36618 = true := by
  decide +kernel
def t36617 : CertTree := (.dual 10005 [(96,p 0xbae5a0e2d0614828841079a3082),(289,p 0xbae5a0e250610828841079a3082),(1923,p 0x1744841c48a1082),(1154,p 0x842038a1082)] [])
theorem t36617_ok : checkTreeNode 12 85 9 [1,0,0,8,6,4,7,0,0,3,2] [] [] t36617 = true := by
  decide +kernel
def t36616 : CertTree := (.branch false t68175 [(1,t68176),(3,t68177),(7,t68178),(8,t68179)])
theorem t36616_ok : checkTreeNode 12 85 9 [1,0,8,0,6,4,7,0,0,3,2] [] [] t36616 = true := by
  dsimp only [t36616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68175_ok,t68176_ok,t68177_ok,t68178_ok,t68179_ok]
  decide +kernel
def t36615 : CertTree := (.dual 1 [(1,p 0x1321081218c6)] [])
theorem t36615_ok : checkTreeNode 12 85 9 [1,8,0,0,6,4,7,0,0,3,2] [] [] t36615 = true := by
  decide +kernel
def t36614 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c21051e6962882),(1,p 0xbae4a0e21061a5922082),(2,p 0xbae420e21061a4922082),(3,p 0x5d121071638e1882),(1,p 0x421010840a1082)] [])
theorem t36614_ok : checkTreeNode 12 85 9 [1,0,0,0,6,4,7,0,0,3,2] [8] [] t36614 = true := by
  decide +kernel
def t36613 : CertTree := (.conflictDup 3 5 8 11)
theorem t36613_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,0,0,8,3,2] [] [] t36613 = true := by
  decide +kernel
def t36612 : CertTree := (.branch false t68170 [(1,t68171),(2,t68172),(6,t68173),(8,t68174)])
theorem t36612_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,0,8,0,3,2] [] [] t36612 = true := by
  dsimp only [t36612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68170_ok,t68171_ok,t68172_ok,t68173_ok,t68174_ok]
  decide +kernel
def t36611 : CertTree := (.dual 10005 [(96,p 0xbae5a0e2d0614828841079a3082),(289,p 0xbae5a0e250610828841079a3082),(1923,p 0x1744841c48a1082),(1154,p 0x842038a1082)] [])
theorem t36611_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,8,0,0,3,2] [] [] t36611 = true := by
  decide +kernel
def t36610 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36610_ok : checkTreeNode 12 85 9 [1,0,8,7,6,4,0,0,0,3,2] [] [] t36610 = true := by
  decide +kernel
def t36609 : CertTree := (.advance 0 2 t68169)
theorem t36609_ok : checkTreeNode 12 85 9 [1,8,0,7,6,4,0,0,0,3,2] [] [] t36609 = true := by
  dsimp only [t36609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68169_ok]
  decide +kernel
def t36608 : CertTree := (.dual 48 [(2,p 0x175d724e61072873906962882),(1,p 0xbae99073073945922082),(2,p 0xbae89073073944922082),(3,p 0x5d144739838e1882),(1,p 0x111ce70a1082)] [])
theorem t36608_ok : checkTreeNode 12 85 9 [1,0,0,7,6,4,0,0,0,3,2] [8] [] t36608 = true := by
  decide +kernel
def t36607 : CertTree := (.branch false t68164 [(1,t68165),(3,t68166),(6,t68167),(7,t68168)])
theorem t36607_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,0,8,3,2] [] [] t36607 = true := by
  dsimp only [t36607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68164_ok,t68165_ok,t68166_ok,t68167_ok,t68168_ok]
  decide +kernel
def t36606 : CertTree := (.branch false t68159 [(1,t68160),(3,t68161),(6,t68162),(8,t68163)])
theorem t36606_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,8,0,3,2] [] [] t36606 = true := by
  dsimp only [t36606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68159_ok,t68160_ok,t68161_ok,t68162_ok,t68163_ok]
  decide +kernel
def t36605 : CertTree := (.branch false t68154 [(1,t68155),(3,t68156),(7,t68157),(8,t68158)])
theorem t36605_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,8,0,0,3,2] [] [] t36605 = true := by
  dsimp only [t36605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68154_ok,t68155_ok,t68156_ok,t68157_ok,t68158_ok]
  decide +kernel
def t36604 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36604_ok : checkTreeNode 12 85 9 [1,0,7,8,6,4,0,0,0,3,2] [] [] t36604 = true := by
  decide +kernel
def t36603 : CertTree := (.advance 0 2 t68153)
theorem t36603_ok : checkTreeNode 12 85 9 [1,8,7,0,6,4,0,0,0,3,2] [] [] t36603 = true := by
  dsimp only [t36603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68153_ok]
  decide +kernel
def t36602 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t36602_ok : checkTreeNode 12 85 9 [1,0,7,0,6,4,0,0,0,3,2] [8] [] t36602 = true := by
  decide +kernel
def t36601 : CertTree := (.branch false t68147 [(2,t68148),(3,t68149),(6,t68150),(7,t68151),(8,t68152)])
theorem t36601_ok : checkTreeNode 12 85 9 [1,7,0,0,6,4,0,0,0,3,2] [] [] t36601 = true := by
  dsimp only [t36601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68147_ok,t68148_ok,t68149_ok,t68150_ok,t68151_ok,t68152_ok]
  decide +kernel
def t18515 : CertTree := (.conflictDup 4 6 8 10)
theorem t18515_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,0,7,3,2] [] [] t18515 = true := by
  decide +kernel
def t18514 : CertTree := (.branch false t36620 [(1,t36621),(2,t36622),(3,t36623),(6,t36624),(8,t36625)])
theorem t18514_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,7,0,3,2] [] [] t18514 = true := by
  dsimp only [t18514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36620_ok,t36621_ok,t36622_ok,t36623_ok,t36624_ok,t36625_ok]
  decide +kernel
def t18513 : CertTree := (.branch false t36614 [(1,t36615),(2,t36616),(3,t36617),(7,t36618),(8,t36619)])
theorem t18513_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,7,0,0,3,2] [] [] t18513 = true := by
  dsimp only [t18513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36614_ok,t36615_ok,t36616_ok,t36617_ok,t36618_ok,t36619_ok]
  decide +kernel
def t18512 : CertTree := (.branch false t36608 [(1,t36609),(2,t36610),(6,t36611),(7,t36612),(8,t36613)])
theorem t18512_ok : checkTreeNode 12 85 8 [1,0,0,7,6,4,0,0,0,3,2] [] [] t18512 = true := by
  dsimp only [t18512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36608_ok,t36609_ok,t36610_ok,t36611_ok,t36612_ok,t36613_ok]
  decide +kernel
def t18511 : CertTree := (.branch false t36602 [(1,t36603),(3,t36604),(6,t36605),(7,t36606),(8,t36607)])
theorem t18511_ok : checkTreeNode 12 85 8 [1,0,7,0,6,4,0,0,0,3,2] [] [] t18511 = true := by
  dsimp only [t18511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36602_ok,t36603_ok,t36604_ok,t36605_ok,t36606_ok,t36607_ok]
  decide +kernel
def t18510 : CertTree := (.advance 0 2 t36601)
theorem t18510_ok : checkTreeNode 12 85 8 [1,7,0,0,6,4,0,0,0,3,2] [] [] t18510 = true := by
  dsimp only [t18510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36601_ok]
  decide +kernel
def t18509 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e6962882),(1,p 0x2eba641cc1ce51a5922082),(2,p 0x2eba241cc1ce51a4922082),(3,p 0x174511ce61638e1882),(1,p 0x2239ce10840a1082)] [])
theorem t18509_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,0,0,3,2] [7] [] t18509 = true := by
  decide +kernel
def t8632 : CertTree := (.branch false t18509 [(1,t18510),(2,t18511),(3,t18512),(6,t18513),(7,t18514),(8,t18515)])
theorem t8632_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,0,0,3,2] [] [] t8632 = true := by
  dsimp only [t8632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18509_ok,t18510_ok,t18511_ok,t18512_ok,t18513_ok,t18514_ok,t18515_ok]
  decide +kernel
end Pure12L85
