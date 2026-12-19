import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210390 : CertTree := (.conflictDup 4 7 8 11)
theorem t210390_ok : checkTreeNode 12 85 17 [1,7,13,5,10,9,3,11,16,2,4] [] [] t210390 = true := by
  decide +kernel
def t210389 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210389_ok : checkTreeNode 12 85 17 [1,7,13,5,10,9,3,11,0,2,4] [16] [] t210389 = true := by
  decide +kernel
def t208809 : CertTree := (.branch false t210389 [(8,t210390)])
theorem t208809_ok : checkTreeNode 12 85 16 [1,7,13,5,10,9,3,11,0,2,4] [] [] t208809 = true := by
  dsimp only [t208809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210389_ok,t210390_ok]
  decide +kernel
def t203467 : CertTree := (.conflictDup 4 7 7 10)
theorem t203467_ok : checkTreeNode 12 85 15 [1,7,0,5,12,10,3,14,9,2,4] [] [] t203467 = true := by
  decide +kernel
def t203466 : CertTree := (.conflictDup 0 3 4 6)
theorem t203466_ok : checkTreeNode 12 85 15 [1,7,14,5,12,10,3,0,9,2,4] [] [] t203466 = true := by
  decide +kernel
def t203465 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203465_ok : checkTreeNode 12 85 15 [1,7,0,5,12,10,3,0,9,2,4] [14] [] t203465 = true := by
  decide +kernel
def t203464 : CertTree := (.conflictDup 0 4 7 10)
theorem t203464_ok : checkTreeNode 12 85 15 [1,7,12,5,0,10,3,14,9,2,4] [] [] t203464 = true := by
  decide +kernel
def t203463 : CertTree := (.conflictDup 1 4 4 6)
theorem t203463_ok : checkTreeNode 12 85 15 [1,7,12,5,14,10,3,0,9,2,4] [] [] t203463 = true := by
  decide +kernel
def t203462 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203462_ok : checkTreeNode 12 85 15 [1,7,12,5,0,10,3,0,9,2,4] [14] [] t203462 = true := by
  decide +kernel
def t203461 : CertTree := (.conflictDup 3 5 8 10)
theorem t203461_ok : checkTreeNode 12 85 15 [1,7,0,5,11,10,3,9,14,2,4] [] [] t203461 = true := by
  decide +kernel
def t203460 : CertTree := (.conflictDup 0 3 5 8)
theorem t203460_ok : checkTreeNode 12 85 15 [1,7,14,5,11,10,3,9,0,2,4] [] [] t203460 = true := by
  decide +kernel
def t203459 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203459_ok : checkTreeNode 12 85 15 [1,7,0,5,11,10,3,9,0,2,4] [14] [] t203459 = true := by
  decide +kernel
def t203458 : CertTree := (.conflictDup 2 4 8 10)
theorem t203458_ok : checkTreeNode 12 85 15 [1,7,11,5,0,10,3,9,14,2,4] [] [] t203458 = true := by
  decide +kernel
def t203457 : CertTree := (.conflictDup 0 4 4 6)
theorem t203457_ok : checkTreeNode 12 85 15 [1,7,11,5,14,10,3,9,0,2,4] [] [] t203457 = true := by
  decide +kernel
def t203456 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203456_ok : checkTreeNode 12 85 15 [1,7,11,5,0,10,3,9,0,2,4] [14] [] t203456 = true := by
  decide +kernel
def t203455 : CertTree := (.conflictDup 4 6 8 11)
theorem t203455_ok : checkTreeNode 12 85 15 [1,7,0,5,11,9,3,10,14,2,4] [] [] t203455 = true := by
  decide +kernel
def t203454 : CertTree := (.conflictDup 0 3 5 8)
theorem t203454_ok : checkTreeNode 12 85 15 [1,7,14,5,11,9,3,10,0,2,4] [] [] t203454 = true := by
  decide +kernel
def t203453 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203453_ok : checkTreeNode 12 85 15 [1,7,0,5,11,9,3,10,0,2,4] [14] [] t203453 = true := by
  decide +kernel
def t203452 : CertTree := (.conflictDup 2 4 8 10)
theorem t203452_ok : checkTreeNode 12 85 15 [1,7,11,5,0,9,3,10,14,2,4] [] [] t203452 = true := by
  decide +kernel
def t203451 : CertTree := (.conflictDup 1 4 4 6)
theorem t203451_ok : checkTreeNode 12 85 15 [1,7,11,5,14,9,3,10,0,2,4] [] [] t203451 = true := by
  decide +kernel
def t203450 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t203450_ok : checkTreeNode 12 85 15 [1,7,11,5,0,9,3,10,0,2,4] [14] [] t203450 = true := by
  decide +kernel
def t203449 : CertTree := (.conflictDup 6 8 8 11)
theorem t203449_ok : checkTreeNode 12 85 15 [1,7,0,5,10,9,3,14,11,2,4] [] [] t203449 = true := by
  decide +kernel
def t203448 : CertTree := (.conflictDup 0 3 4 7)
theorem t203448_ok : checkTreeNode 12 85 15 [1,7,14,5,10,9,3,0,11,2,4] [] [] t203448 = true := by
  decide +kernel
def t203447 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203447_ok : checkTreeNode 12 85 15 [1,7,0,5,10,9,3,0,11,2,4] [14] [] t203447 = true := by
  decide +kernel
def t203446 : CertTree := (.advance 3 5 t208809)
theorem t203446_ok : checkTreeNode 12 85 15 [1,7,13,5,10,9,3,11,0,2,4] [] [] t203446 = true := by
  dsimp only [t203446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208809_ok]
  decide +kernel
def t190836 : CertTree := (.conflictDup 1 3 8 11)
theorem t190836_ok : checkTreeNode 12 85 14 [1,8,11,5,0,12,3,7,13,2,4] [] [] t190836 = true := by
  decide +kernel
def t190835 : CertTree := (.conflictDup 0 4 4 6)
theorem t190835_ok : checkTreeNode 12 85 14 [1,8,11,5,13,12,3,7,0,2,4] [] [] t190835 = true := by
  decide +kernel
def t190834 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190834_ok : checkTreeNode 12 85 14 [1,8,11,5,0,12,3,7,0,2,4] [13] [] t190834 = true := by
  decide +kernel
def t190833 : CertTree := (.conflictDup 0 4 7 9)
theorem t190833_ok : checkTreeNode 12 85 14 [1,8,11,5,0,7,3,13,12,2,4] [] [] t190833 = true := by
  decide +kernel
def t190832 : CertTree := (.conflictDup 3 5 8 11)
theorem t190832_ok : checkTreeNode 12 85 14 [1,8,11,5,13,7,3,0,12,2,4] [] [] t190832 = true := by
  decide +kernel
def t190831 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t190831_ok : checkTreeNode 12 85 14 [1,8,11,5,0,7,3,0,12,2,4] [13] [] t190831 = true := by
  decide +kernel
def t190830 : CertTree := (.conflictDup 1 3 8 11)
theorem t190830_ok : checkTreeNode 12 85 14 [1,8,11,5,0,7,3,12,13,2,4] [] [] t190830 = true := by
  decide +kernel
def t190829 : CertTree := (.conflictDup 0 3 4 6)
theorem t190829_ok : checkTreeNode 12 85 14 [1,8,11,5,13,7,3,12,0,2,4] [] [] t190829 = true := by
  decide +kernel
def t190828 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t190828_ok : checkTreeNode 12 85 14 [1,8,11,5,0,7,3,12,0,2,4] [13] [] t190828 = true := by
  decide +kernel
def t190827 : CertTree := (.conflictDup 1 4 7 9)
theorem t190827_ok : checkTreeNode 12 85 14 [1,9,7,5,0,0,3,8,13,2,4] [] [] t190827 = true := by
  decide +kernel
def t190826 : CertTree := (.conflictDup 1 3 5 7)
theorem t190826_ok : checkTreeNode 12 85 14 [1,9,7,5,0,13,3,8,0,2,4] [] [] t190826 = true := by
  decide +kernel
def t190825 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4473143988)] [])
theorem t190825_ok : checkTreeNode 12 85 14 [1,9,7,5,13,0,3,8,0,2,4] [] [] t190825 = true := by
  decide +kernel
def t190824 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t190824_ok : checkTreeNode 12 85 14 [1,9,7,5,0,0,3,8,0,2,4] [13] [] t190824 = true := by
  decide +kernel
def t190823 : CertTree := (.branch false t203465 [(2,t203466),(7,t203467)])
theorem t190823_ok : checkTreeNode 12 85 14 [1,7,0,5,12,10,3,0,9,2,4] [] [] t190823 = true := by
  dsimp only [t190823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203465_ok,t203466_ok,t203467_ok]
  decide +kernel
def t190822 : CertTree := (.branch false t203462 [(4,t203463),(7,t203464)])
theorem t190822_ok : checkTreeNode 12 85 14 [1,7,12,5,0,10,3,0,9,2,4] [] [] t190822 = true := by
  dsimp only [t190822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203462_ok,t203463_ok,t203464_ok]
  decide +kernel
def t190821 : CertTree := (.branch false t203459 [(2,t203460),(8,t203461)])
theorem t190821_ok : checkTreeNode 12 85 14 [1,7,0,5,11,10,3,9,0,2,4] [] [] t190821 = true := by
  dsimp only [t190821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203459_ok,t203460_ok,t203461_ok]
  decide +kernel
def t190820 : CertTree := (.branch false t203456 [(4,t203457),(8,t203458)])
theorem t190820_ok : checkTreeNode 12 85 14 [1,7,11,5,0,10,3,9,0,2,4] [] [] t190820 = true := by
  dsimp only [t190820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203456_ok,t203457_ok,t203458_ok]
  decide +kernel
def t190819 : CertTree := (.conflictDup 3 5 8 10)
theorem t190819_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,3,9,13,2,4] [] [] t190819 = true := by
  decide +kernel
def t190818 : CertTree := (.conflictDup 0 3 4 6)
theorem t190818_ok : checkTreeNode 12 85 14 [1,7,13,5,10,11,3,9,0,2,4] [] [] t190818 = true := by
  decide +kernel
def t190817 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190817_ok : checkTreeNode 12 85 14 [1,7,0,5,10,11,3,9,0,2,4] [13] [] t190817 = true := by
  decide +kernel
def t190816 : CertTree := (.conflictDup 0 3 8 11)
theorem t190816_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,3,9,13,2,4] [] [] t190816 = true := by
  decide +kernel
def t190815 : CertTree := (.conflictDup 2 4 5 7)
theorem t190815_ok : checkTreeNode 12 85 14 [1,7,11,5,10,13,3,9,0,2,4] [] [] t190815 = true := by
  decide +kernel
def t190814 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190814_ok : checkTreeNode 12 85 14 [1,7,11,5,10,0,3,9,0,2,4] [13] [] t190814 = true := by
  decide +kernel
def t190813 : CertTree := (.conflictDup 2 4 8 10)
theorem t190813_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,3,9,13,2,4] [] [] t190813 = true := by
  decide +kernel
def t190812 : CertTree := (.conflictDup 3 5 5 7)
theorem t190812_ok : checkTreeNode 12 85 14 [1,7,10,5,11,13,3,9,0,2,4] [] [] t190812 = true := by
  decide +kernel
def t190811 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t190811_ok : checkTreeNode 12 85 14 [1,7,10,5,11,0,3,9,0,2,4] [13] [] t190811 = true := by
  decide +kernel
def t190810 : CertTree := (.branch false t203453 [(2,t203454),(8,t203455)])
theorem t190810_ok : checkTreeNode 12 85 14 [1,7,0,5,11,9,3,10,0,2,4] [] [] t190810 = true := by
  dsimp only [t190810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203453_ok,t203454_ok,t203455_ok]
  decide +kernel
def t190809 : CertTree := (.branch false t203450 [(4,t203451),(8,t203452)])
theorem t190809_ok : checkTreeNode 12 85 14 [1,7,11,5,0,9,3,10,0,2,4] [] [] t190809 = true := by
  dsimp only [t190809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203450_ok,t203451_ok,t203452_ok]
  decide +kernel
def t190808 : CertTree := (.branch false t203447 [(2,t203448),(7,t203449)])
theorem t190808_ok : checkTreeNode 12 85 14 [1,7,0,5,10,9,3,0,11,2,4] [] [] t190808 = true := by
  dsimp only [t190808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203447_ok,t203448_ok,t203449_ok]
  decide +kernel
def t190807 : CertTree := (.conflictDup 4 6 8 11)
theorem t190807_ok : checkTreeNode 12 85 14 [1,7,0,5,10,9,3,11,13,2,4] [] [] t190807 = true := by
  decide +kernel
def t190806 : CertTree := (.advance 6 8 t203446)
theorem t190806_ok : checkTreeNode 12 85 14 [1,7,13,5,10,9,3,11,0,2,4] [] [] t190806 = true := by
  dsimp only [t190806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203446_ok]
  decide +kernel
def t190805 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190805_ok : checkTreeNode 12 85 14 [1,7,0,5,10,9,3,11,0,2,4] [13] [] t190805 = true := by
  decide +kernel
def t165805 : CertTree := (.conflictDup 5 7 8 10)
theorem t165805_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,3,7,12,2,4] [] [] t165805 = true := by
  decide +kernel
def t165804 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t165804_ok : checkTreeNode 12 85 13 [1,8,0,5,12,11,3,7,0,2,4] [] [] t165804 = true := by
  decide +kernel
def t165803 : CertTree := (.conflictDup 0 3 5 8)
theorem t165803_ok : checkTreeNode 12 85 13 [1,8,12,5,0,11,3,7,0,2,4] [] [] t165803 = true := by
  decide +kernel
def t165802 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165802_ok : checkTreeNode 12 85 13 [1,8,0,5,0,11,3,7,0,2,4] [12] [] t165802 = true := by
  decide +kernel
def t165801 : CertTree := (.conflictDup 0 4 7 11)
theorem t165801_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,3,7,12,2,4] [] [] t165801 = true := by
  decide +kernel
def t165800 : CertTree := (.branch false t190834 [(4,t190835),(8,t190836)])
theorem t165800_ok : checkTreeNode 12 85 13 [1,8,11,5,0,12,3,7,0,2,4] [] [] t165800 = true := by
  dsimp only [t165800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190834_ok,t190835_ok,t190836_ok]
  decide +kernel
def t165799 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t165799_ok : checkTreeNode 12 85 13 [1,8,11,5,12,0,3,7,0,2,4] [] [] t165799 = true := by
  decide +kernel
def t165798 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t165798_ok : checkTreeNode 12 85 13 [1,8,11,5,0,0,3,7,0,2,4] [12] [] t165798 = true := by
  decide +kernel
def t165797 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165797_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,12,11,2,4] [] [] t165797 = true := by
  decide +kernel
def t165796 : CertTree := (.conflictDup 3 5 8 11)
theorem t165796_ok : checkTreeNode 12 85 13 [1,8,0,5,12,7,3,0,11,2,4] [] [] t165796 = true := by
  decide +kernel
def t165795 : CertTree := (.conflictDup 2 4 8 11)
theorem t165795_ok : checkTreeNode 12 85 13 [1,8,12,5,0,7,3,0,11,2,4] [] [] t165795 = true := by
  decide +kernel
def t165794 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165794_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,0,11,2,4] [12] [] t165794 = true := by
  decide +kernel
def t165793 : CertTree := (.conflictDup 6 8 8 10)
theorem t165793_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,11,12,2,4] [] [] t165793 = true := by
  decide +kernel
def t165792 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t165792_ok : checkTreeNode 12 85 13 [1,8,0,5,12,7,3,11,0,2,4] [] [] t165792 = true := by
  decide +kernel
def t165791 : CertTree := (.conflictDup 0 3 5 8)
theorem t165791_ok : checkTreeNode 12 85 13 [1,8,12,5,0,7,3,11,0,2,4] [] [] t165791 = true := by
  decide +kernel
def t165790 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165790_ok : checkTreeNode 12 85 13 [1,8,0,5,0,7,3,11,0,2,4] [12] [] t165790 = true := by
  decide +kernel
def t165789 : CertTree := (.conflictDup 4 6 8 11)
theorem t165789_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,3,0,12,2,4] [] [] t165789 = true := by
  decide +kernel
def t165788 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t165788_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,3,12,0,2,4] [] [] t165788 = true := by
  decide +kernel
def t165787 : CertTree := (.conflictDup 0 3 4 7)
theorem t165787_ok : checkTreeNode 12 85 13 [1,8,12,5,11,7,3,0,0,2,4] [] [] t165787 = true := by
  decide +kernel
def t165786 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165786_ok : checkTreeNode 12 85 13 [1,8,0,5,11,7,3,0,0,2,4] [12] [] t165786 = true := by
  decide +kernel
def t165785 : CertTree := (.branch false t190831 [(4,t190832),(7,t190833)])
theorem t165785_ok : checkTreeNode 12 85 13 [1,8,11,5,0,7,3,0,12,2,4] [] [] t165785 = true := by
  dsimp only [t165785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190831_ok,t190832_ok,t190833_ok]
  decide +kernel
def t165784 : CertTree := (.branch false t190828 [(4,t190829),(8,t190830)])
theorem t165784_ok : checkTreeNode 12 85 13 [1,8,11,5,0,7,3,12,0,2,4] [] [] t165784 = true := by
  dsimp only [t165784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190828_ok,t190829_ok,t190830_ok]
  decide +kernel
def t165783 : CertTree := (.conflictDup 1 3 4 6)
theorem t165783_ok : checkTreeNode 12 85 13 [1,8,11,5,12,7,3,0,0,2,4] [] [] t165783 = true := by
  decide +kernel
def t165782 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165782_ok : checkTreeNode 12 85 13 [1,8,11,5,0,7,3,0,0,2,4] [12] [] t165782 = true := by
  decide +kernel
def t165781 : CertTree := (.branch false t190824 [(4,t190825),(5,t190826),(8,t190827)])
theorem t165781_ok : checkTreeNode 12 85 13 [1,9,7,5,0,0,3,8,0,2,4] [] [] t165781 = true := by
  dsimp only [t165781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190824_ok,t190825_ok,t190826_ok,t190827_ok]
  decide +kernel
def t165780 : CertTree := (.conflictDup 6 8 8 11)
theorem t165780_ok : checkTreeNode 12 85 13 [1,7,0,5,0,10,3,12,9,2,4] [] [] t165780 = true := by
  decide +kernel
def t165779 : CertTree := (.advance 5 7 t190823)
theorem t165779_ok : checkTreeNode 12 85 13 [1,7,0,5,12,10,3,0,9,2,4] [] [] t165779 = true := by
  dsimp only [t165779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190823_ok]
  decide +kernel
def t165778 : CertTree := (.advance 5 7 t190822)
theorem t165778_ok : checkTreeNode 12 85 13 [1,7,12,5,0,10,3,0,9,2,4] [] [] t165778 = true := by
  dsimp only [t165778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190822_ok]
  decide +kernel
def t165777 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165777_ok : checkTreeNode 12 85 13 [1,7,0,5,0,10,3,0,9,2,4] [12] [] t165777 = true := by
  decide +kernel
def t165776 : CertTree := (.advance 5 7 t190821)
theorem t165776_ok : checkTreeNode 12 85 13 [1,7,0,5,11,10,3,9,0,2,4] [] [] t165776 = true := by
  dsimp only [t165776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190821_ok]
  decide +kernel
def t165775 : CertTree := (.advance 5 7 t190820)
theorem t165775_ok : checkTreeNode 12 85 13 [1,7,11,5,0,10,3,9,0,2,4] [] [] t165775 = true := by
  dsimp only [t165775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190820_ok]
  decide +kernel
def t165774 : CertTree := (.branch false t190817 [(2,t190818),(8,t190819)])
theorem t165774_ok : checkTreeNode 12 85 13 [1,7,0,5,10,11,3,9,0,2,4] [] [] t165774 = true := by
  dsimp only [t165774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190817_ok,t190818_ok,t190819_ok]
  decide +kernel
def t165773 : CertTree := (.branch false t190814 [(5,t190815),(8,t190816)])
theorem t165773_ok : checkTreeNode 12 85 13 [1,7,11,5,10,0,3,9,0,2,4] [] [] t165773 = true := by
  dsimp only [t165773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190814_ok,t190815_ok,t190816_ok]
  decide +kernel
def t165772 : CertTree := (.branch false t190811 [(5,t190812),(8,t190813)])
theorem t165772_ok : checkTreeNode 12 85 13 [1,7,10,5,11,0,3,9,0,2,4] [] [] t165772 = true := by
  dsimp only [t165772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190811_ok,t190812_ok,t190813_ok]
  decide +kernel
def t165771 : CertTree := (.advance 6 8 t190810)
theorem t165771_ok : checkTreeNode 12 85 13 [1,7,0,5,11,9,3,10,0,2,4] [] [] t165771 = true := by
  dsimp only [t165771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190810_ok]
  decide +kernel
def t165770 : CertTree := (.advance 6 8 t190809)
theorem t165770_ok : checkTreeNode 12 85 13 [1,7,11,5,0,9,3,10,0,2,4] [] [] t165770 = true := by
  dsimp only [t165770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190809_ok]
  decide +kernel
def t165769 : CertTree := (.advance 8 10 t190808)
theorem t165769_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,3,0,11,2,4] [] [] t165769 = true := by
  dsimp only [t165769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190808_ok]
  decide +kernel
def t165768 : CertTree := (.branch false t190805 [(2,t190806),(8,t190807)])
theorem t165768_ok : checkTreeNode 12 85 13 [1,7,0,5,10,9,3,11,0,2,4] [] [] t165768 = true := by
  dsimp only [t165768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190805_ok,t190806_ok,t190807_ok]
  decide +kernel
def t129408 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t129408_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,3,7,11,2,4] [] [] t129408 = true := by
  decide +kernel
def t129407 : CertTree := (.branch false t165802 [(2,t165803),(4,t165804),(8,t165805)])
theorem t129407_ok : checkTreeNode 12 85 12 [1,8,0,5,0,11,3,7,0,2,4] [] [] t129407 = true := by
  dsimp only [t129407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165802_ok,t165803_ok,t165804_ok,t165805_ok]
  decide +kernel
def t129406 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t129406_ok : checkTreeNode 12 85 12 [1,8,0,5,11,0,3,7,0,2,4] [] [] t129406 = true := by
  decide +kernel
def t129405 : CertTree := (.branch false t165798 [(4,t165799),(5,t165800),(8,t165801)])
theorem t129405_ok : checkTreeNode 12 85 12 [1,8,11,5,0,0,3,7,0,2,4] [] [] t129405 = true := by
  dsimp only [t129405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165798_ok,t165799_ok,t165800_ok,t165801_ok]
  decide +kernel
def t129404 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t129404_ok : checkTreeNode 12 85 12 [1,8,0,5,0,0,3,7,0,2,4] [11] [] t129404 = true := by
  decide +kernel
def t129403 : CertTree := (.branch false t165794 [(2,t165795),(4,t165796),(7,t165797)])
theorem t129403_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,3,0,11,2,4] [] [] t129403 = true := by
  dsimp only [t129403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165794_ok,t165795_ok,t165796_ok,t165797_ok]
  decide +kernel
def t129402 : CertTree := (.branch false t165790 [(2,t165791),(4,t165792),(8,t165793)])
theorem t129402_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,3,11,0,2,4] [] [] t129402 = true := by
  dsimp only [t129402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165790_ok,t165791_ok,t165792_ok,t165793_ok]
  decide +kernel
def t129401 : CertTree := (.branch false t165786 [(2,t165787),(7,t165788),(8,t165789)])
theorem t129401_ok : checkTreeNode 12 85 12 [1,8,0,5,11,7,3,0,0,2,4] [] [] t129401 = true := by
  dsimp only [t129401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165786_ok,t165787_ok,t165788_ok,t165789_ok]
  decide +kernel
def t129400 : CertTree := (.branch false t165782 [(4,t165783),(7,t165784),(8,t165785)])
theorem t129400_ok : checkTreeNode 12 85 12 [1,8,11,5,0,7,3,0,0,2,4] [] [] t129400 = true := by
  dsimp only [t129400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165782_ok,t165783_ok,t165784_ok,t165785_ok]
  decide +kernel
def t129399 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t129399_ok : checkTreeNode 12 85 12 [1,8,0,5,0,7,3,0,0,2,4] [11] [] t129399 = true := by
  decide +kernel
def t129398 : CertTree := (.conflictDup 4 6 8 11)
theorem t129398_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,3,0,11,2,4] [] [] t129398 = true := by
  decide +kernel
def t129397 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t129397_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,3,11,0,2,4] [] [] t129397 = true := by
  decide +kernel
def t129396 : CertTree := (.conflictDup 0 3 4 7)
theorem t129396_ok : checkTreeNode 12 85 12 [1,8,11,5,7,10,3,0,0,2,4] [] [] t129396 = true := by
  decide +kernel
def t129395 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129395_ok : checkTreeNode 12 85 12 [1,8,0,5,7,10,3,0,0,2,4] [11] [] t129395 = true := by
  decide +kernel
def t129394 : CertTree := (.advance 2 4 t165781)
theorem t129394_ok : checkTreeNode 12 85 12 [1,9,7,5,0,0,3,8,0,2,4] [] [] t129394 = true := by
  dsimp only [t129394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165781_ok]
  decide +kernel
def t129393 : CertTree := (.branch false t165777 [(2,t165778),(4,t165779),(7,t165780)])
theorem t129393_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,3,0,9,2,4] [] [] t129393 = true := by
  dsimp only [t129393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165777_ok,t165778_ok,t165779_ok,t165780_ok]
  decide +kernel
def t129392 : CertTree := (.conflictDup 5 7 8 10)
theorem t129392_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,3,9,11,2,4] [] [] t129392 = true := by
  decide +kernel
def t129391 : CertTree := (.advance 6 8 t165776)
theorem t129391_ok : checkTreeNode 12 85 12 [1,7,0,5,11,10,3,9,0,2,4] [] [] t129391 = true := by
  dsimp only [t129391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165776_ok]
  decide +kernel
def t129390 : CertTree := (.advance 6 8 t165775)
theorem t129390_ok : checkTreeNode 12 85 12 [1,7,11,5,0,10,3,9,0,2,4] [] [] t129390 = true := by
  dsimp only [t129390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165775_ok]
  decide +kernel
def t129389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129389_ok : checkTreeNode 12 85 12 [1,7,0,5,0,10,3,9,0,2,4] [11] [] t129389 = true := by
  decide +kernel
def t129388 : CertTree := (.dual 10 [(1,p 0x4c831439882c518828c2),(1,p 0x631818c6)] [])
theorem t129388_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,3,9,11,2,4] [] [] t129388 = true := by
  decide +kernel
def t129387 : CertTree := (.advance 6 8 t165774)
theorem t129387_ok : checkTreeNode 12 85 12 [1,7,0,5,10,11,3,9,0,2,4] [] [] t129387 = true := by
  dsimp only [t129387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165774_ok]
  decide +kernel
def t129386 : CertTree := (.advance 6 8 t165773)
theorem t129386_ok : checkTreeNode 12 85 12 [1,7,11,5,10,0,3,9,0,2,4] [] [] t129386 = true := by
  dsimp only [t129386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165773_ok]
  decide +kernel
def t129385 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129385_ok : checkTreeNode 12 85 12 [1,7,0,5,10,0,3,9,0,2,4] [11] [] t129385 = true := by
  decide +kernel
def t129384 : CertTree := (.conflictDup 1 3 8 11)
theorem t129384_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,3,9,11,2,4] [] [] t129384 = true := by
  decide +kernel
def t129383 : CertTree := (.conflictDup 0 4 5 8)
theorem t129383_ok : checkTreeNode 12 85 12 [1,7,10,5,0,11,3,9,0,2,4] [] [] t129383 = true := by
  decide +kernel
def t129382 : CertTree := (.advance 6 8 t165772)
theorem t129382_ok : checkTreeNode 12 85 12 [1,7,10,5,11,0,3,9,0,2,4] [] [] t129382 = true := by
  dsimp only [t129382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165772_ok]
  decide +kernel
def t129381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t129381_ok : checkTreeNode 12 85 12 [1,7,10,5,0,0,3,9,0,2,4] [11] [] t129381 = true := by
  decide +kernel
def t129380 : CertTree := (.conflictDup 6 8 8 10)
theorem t129380_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,3,10,11,2,4] [] [] t129380 = true := by
  decide +kernel
def t129379 : CertTree := (.advance 5 7 t165771)
theorem t129379_ok : checkTreeNode 12 85 12 [1,7,0,5,11,9,3,10,0,2,4] [] [] t129379 = true := by
  dsimp only [t129379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165771_ok]
  decide +kernel
def t129378 : CertTree := (.advance 5 7 t165770)
theorem t129378_ok : checkTreeNode 12 85 12 [1,7,11,5,0,9,3,10,0,2,4] [] [] t129378 = true := by
  dsimp only [t129378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165770_ok]
  decide +kernel
def t129377 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129377_ok : checkTreeNode 12 85 12 [1,7,0,5,0,9,3,10,0,2,4] [11] [] t129377 = true := by
  decide +kernel
def t129376 : CertTree := (.advance 5 7 t165769)
theorem t129376_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,3,0,11,2,4] [] [] t129376 = true := by
  dsimp only [t129376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165769_ok]
  decide +kernel
def t129375 : CertTree := (.advance 5 7 t165768)
theorem t129375_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,3,11,0,2,4] [] [] t129375 = true := by
  dsimp only [t129375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165768_ok]
  decide +kernel
def t129374 : CertTree := (.conflictDup 0 3 4 6)
theorem t129374_ok : checkTreeNode 12 85 12 [1,7,11,5,10,9,3,0,0,2,4] [] [] t129374 = true := by
  decide +kernel
def t129373 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129373_ok : checkTreeNode 12 85 12 [1,7,0,5,10,9,3,0,0,2,4] [11] [] t129373 = true := by
  decide +kernel
def t129372 : CertTree := (.conflictDup 1 3 8 11)
theorem t129372_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,3,0,11,2,4] [] [] t129372 = true := by
  decide +kernel
def t129371 : CertTree := (.conflictDup 0 4 5 8)
theorem t129371_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,3,11,0,2,4] [] [] t129371 = true := by
  decide +kernel
def t129370 : CertTree := (.conflictDup 0 4 4 7)
theorem t129370_ok : checkTreeNode 12 85 12 [1,7,10,5,11,9,3,0,0,2,4] [] [] t129370 = true := by
  decide +kernel
def t129369 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t129369_ok : checkTreeNode 12 85 12 [1,7,10,5,0,9,3,0,0,2,4] [11] [] t129369 = true := by
  decide +kernel
def t129368 : CertTree := (.conflictDup 3 5 6 8)
theorem t129368_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,3,11,10,2,4] [] [] t129368 = true := by
  decide +kernel
def t129367 : CertTree := (.conflictDup 3 5 5 7)
theorem t129367_ok : checkTreeNode 12 85 12 [1,7,0,5,9,11,3,0,10,2,4] [] [] t129367 = true := by
  decide +kernel
def t129366 : CertTree := (.conflictDup 2 4 8 11)
theorem t129366_ok : checkTreeNode 12 85 12 [1,7,11,5,9,0,3,0,10,2,4] [] [] t129366 = true := by
  decide +kernel
def t129365 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t129365_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,3,0,10,2,4] [11] [] t129365 = true := by
  decide +kernel
def t129364 : CertTree := (.conflictDup 6 8 8 10)
theorem t129364_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,3,10,11,2,4] [] [] t129364 = true := by
  decide +kernel
def t129363 : CertTree := (.conflictDup 3 5 5 7)
theorem t129363_ok : checkTreeNode 12 85 12 [1,7,0,5,9,11,3,10,0,2,4] [] [] t129363 = true := by
  decide +kernel
def t129362 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t129362_ok : checkTreeNode 12 85 12 [1,7,11,5,9,0,3,10,0,2,4] [] [] t129362 = true := by
  decide +kernel
def t129361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t129361_ok : checkTreeNode 12 85 12 [1,7,0,5,9,0,3,10,0,2,4] [11] [] t129361 = true := by
  decide +kernel
def t129360 : CertTree := (.conflictDup 5 7 8 10)
theorem t129360_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,3,0,11,2,4] [] [] t129360 = true := by
  decide +kernel
def t129359 : CertTree := (.conflictDup 3 5 6 8)
theorem t129359_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,3,11,0,2,4] [] [] t129359 = true := by
  decide +kernel
def t129358 : CertTree := (.conflictDup 0 3 4 6)
theorem t129358_ok : checkTreeNode 12 85 12 [1,7,11,5,9,10,3,0,0,2,4] [] [] t129358 = true := by
  decide +kernel
def t129357 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129357_ok : checkTreeNode 12 85 12 [1,7,0,5,9,10,3,0,0,2,4] [11] [] t129357 = true := by
  decide +kernel
def t129356 : CertTree := (.conflictDup 1 3 8 11)
theorem t129356_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,3,0,11,2,4] [] [] t129356 = true := by
  decide +kernel
def t129355 : CertTree := (.conflictDup 3 5 6 8)
theorem t129355_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,3,11,0,2,4] [] [] t129355 = true := by
  decide +kernel
def t129354 : CertTree := (.conflictDup 3 5 5 7)
theorem t129354_ok : checkTreeNode 12 85 12 [1,7,10,5,9,11,3,0,0,2,4] [] [] t129354 = true := by
  decide +kernel
def t129353 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t129353_ok : checkTreeNode 12 85 12 [1,7,10,5,9,0,3,0,0,2,4] [11] [] t129353 = true := by
  decide +kernel
def t129352 : CertTree := (.conflictDup 0 3 8 11)
theorem t129352_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,3,10,11,2,4] [] [] t129352 = true := by
  decide +kernel
def t129351 : CertTree := (.conflictDup 2 4 5 7)
theorem t129351_ok : checkTreeNode 12 85 12 [1,7,9,5,0,11,3,10,0,2,4] [] [] t129351 = true := by
  decide +kernel
def t129350 : CertTree := (.conflictDup 1 3 3 5)
theorem t129350_ok : checkTreeNode 12 85 12 [1,7,9,5,11,0,3,10,0,2,4] [] [] t129350 = true := by
  decide +kernel
def t129349 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t129349_ok : checkTreeNode 12 85 12 [1,7,9,5,0,0,3,10,0,2,4] [11] [] t129349 = true := by
  decide +kernel
def t129348 : CertTree := (.conflictDup 0 3 8 11)
theorem t129348_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,3,0,11,2,4] [] [] t129348 = true := by
  decide +kernel
def t129347 : CertTree := (.conflictDup 2 4 6 8)
theorem t129347_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,3,11,0,2,4] [] [] t129347 = true := by
  decide +kernel
def t129346 : CertTree := (.conflictDup 1 4 4 6)
theorem t129346_ok : checkTreeNode 12 85 12 [1,7,9,5,11,10,3,0,0,2,4] [] [] t129346 = true := by
  decide +kernel
def t129345 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t129345_ok : checkTreeNode 12 85 12 [1,7,9,5,0,10,3,0,0,2,4] [11] [] t129345 = true := by
  decide +kernel
def t129344 : CertTree := (.conflictDup 0 3 8 11)
theorem t129344_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,3,0,11,2,4] [] [] t129344 = true := by
  decide +kernel
def t129343 : CertTree := (.conflictDup 2 4 6 8)
theorem t129343_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,3,11,0,2,4] [] [] t129343 = true := by
  decide +kernel
def t129342 : CertTree := (.conflictDup 2 4 5 7)
theorem t129342_ok : checkTreeNode 12 85 12 [1,7,9,5,10,11,3,0,0,2,4] [] [] t129342 = true := by
  decide +kernel
def t129341 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t129341_ok : checkTreeNode 12 85 12 [1,7,9,5,10,0,3,0,0,2,4] [11] [] t129341 = true := by
  decide +kernel
def t91854 : CertTree := (.branch false t129404 [(2,t129405),(4,t129406),(5,t129407),(8,t129408)])
theorem t91854_ok : checkTreeNode 12 85 11 [1,8,0,5,0,0,3,7,0,2,4] [] [] t91854 = true := by
  dsimp only [t91854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129404_ok,t129405_ok,t129406_ok,t129407_ok,t129408_ok]
  decide +kernel
def t91853 : CertTree := (.branch false t129399 [(2,t129400),(4,t129401),(7,t129402),(8,t129403)])
theorem t91853_ok : checkTreeNode 12 85 11 [1,8,0,5,0,7,3,0,0,2,4] [] [] t91853 = true := by
  dsimp only [t91853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129399_ok,t129400_ok,t129401_ok,t129402_ok,t129403_ok]
  decide +kernel
def t91852 : CertTree := (.conflictDup 3 5 8 10)
theorem t91852_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,3,0,10,2,4] [] [] t91852 = true := by
  decide +kernel
def t91851 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91851_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,3,10,0,2,4] [] [] t91851 = true := by
  decide +kernel
def t91850 : CertTree := (.branch false t129395 [(2,t129396),(7,t129397),(8,t129398)])
theorem t91850_ok : checkTreeNode 12 85 11 [1,8,0,5,7,10,3,0,0,2,4] [] [] t91850 = true := by
  dsimp only [t91850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129395_ok,t129396_ok,t129397_ok,t129398_ok]
  decide +kernel
def t91849 : CertTree := (.dual 10003 [(714,p 0xbae520e4473143988),(715,p 0xbaa4a0e4473143988)] [])
theorem t91849_ok : checkTreeNode 12 85 11 [1,8,10,5,7,0,3,0,0,2,4] [] [] t91849 = true := by
  decide +kernel
def t91848 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91848_ok : checkTreeNode 12 85 11 [1,8,0,5,7,0,3,0,0,2,4] [10] [] t91848 = true := by
  decide +kernel
def t91847 : CertTree := (.advance 6 8 t129394)
theorem t91847_ok : checkTreeNode 12 85 11 [1,9,7,5,0,0,3,8,0,2,4] [] [] t91847 = true := by
  dsimp only [t91847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129394_ok]
  decide +kernel
def t91846 : CertTree := (.dual 8 [(1,p 0x89e39482c518820c2),(1,p 0x318c)] [])
theorem t91846_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,10,9,2,4] [] [] t91846 = true := by
  decide +kernel
def t91845 : CertTree := (.advance 8 10 t129393)
theorem t91845_ok : checkTreeNode 12 85 11 [1,7,0,5,0,10,3,0,9,2,4] [] [] t91845 = true := by
  dsimp only [t91845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129393_ok]
  decide +kernel
def t91844 : CertTree := (.conflictDup 3 5 8 11)
theorem t91844_ok : checkTreeNode 12 85 11 [1,7,0,5,10,0,3,0,9,2,4] [] [] t91844 = true := by
  decide +kernel
def t91843 : CertTree := (.conflictDup 2 4 8 11)
theorem t91843_ok : checkTreeNode 12 85 11 [1,7,10,5,0,0,3,0,9,2,4] [] [] t91843 = true := by
  decide +kernel
def t91842 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t91842_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,0,9,2,4] [10] [] t91842 = true := by
  decide +kernel
def t91841 : CertTree := (.conflictDup 6 8 8 10)
theorem t91841_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,9,10,2,4] [] [] t91841 = true := by
  decide +kernel
def t91840 : CertTree := (.branch false t129389 [(2,t129390),(4,t129391),(8,t129392)])
theorem t91840_ok : checkTreeNode 12 85 11 [1,7,0,5,0,10,3,9,0,2,4] [] [] t91840 = true := by
  dsimp only [t91840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129389_ok,t129390_ok,t129391_ok,t129392_ok]
  decide +kernel
def t91839 : CertTree := (.branch false t129385 [(2,t129386),(5,t129387),(8,t129388)])
theorem t91839_ok : checkTreeNode 12 85 11 [1,7,0,5,10,0,3,9,0,2,4] [] [] t91839 = true := by
  dsimp only [t91839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129385_ok,t129386_ok,t129387_ok,t129388_ok]
  decide +kernel
def t91838 : CertTree := (.branch false t129381 [(4,t129382),(5,t129383),(8,t129384)])
theorem t91838_ok : checkTreeNode 12 85 11 [1,7,10,5,0,0,3,9,0,2,4] [] [] t91838 = true := by
  dsimp only [t91838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129381_ok,t129382_ok,t129383_ok,t129384_ok]
  decide +kernel
def t91837 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91837_ok : checkTreeNode 12 85 11 [1,7,0,5,0,0,3,9,0,2,4] [10] [] t91837 = true := by
  decide +kernel
def t91836 : CertTree := (.conflictDup 5 7 8 10)
theorem t91836_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,3,0,10,2,4] [] [] t91836 = true := by
  decide +kernel
def t91835 : CertTree := (.branch false t129377 [(2,t129378),(4,t129379),(8,t129380)])
theorem t91835_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,3,10,0,2,4] [] [] t91835 = true := by
  dsimp only [t91835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129377_ok,t129378_ok,t129379_ok,t129380_ok]
  decide +kernel
def t91834 : CertTree := (.branch false t129373 [(2,t129374),(7,t129375),(8,t129376)])
theorem t91834_ok : checkTreeNode 12 85 11 [1,7,0,5,10,9,3,0,0,2,4] [] [] t91834 = true := by
  dsimp only [t91834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129373_ok,t129374_ok,t129375_ok,t129376_ok]
  decide +kernel
def t91833 : CertTree := (.branch false t129369 [(4,t129370),(7,t129371),(8,t129372)])
theorem t91833_ok : checkTreeNode 12 85 11 [1,7,10,5,0,9,3,0,0,2,4] [] [] t91833 = true := by
  dsimp only [t91833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129369_ok,t129370_ok,t129371_ok,t129372_ok]
  decide +kernel
def t91832 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91832_ok : checkTreeNode 12 85 11 [1,7,0,5,0,9,3,0,0,2,4] [10] [] t91832 = true := by
  decide +kernel
def t91831 : CertTree := (.branch false t129365 [(2,t129366),(5,t129367),(7,t129368)])
theorem t91831_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,3,0,10,2,4] [] [] t91831 = true := by
  dsimp only [t91831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129365_ok,t129366_ok,t129367_ok,t129368_ok]
  decide +kernel
def t91830 : CertTree := (.branch false t129361 [(2,t129362),(5,t129363),(8,t129364)])
theorem t91830_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,3,10,0,2,4] [] [] t91830 = true := by
  dsimp only [t91830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129361_ok,t129362_ok,t129363_ok,t129364_ok]
  decide +kernel
def t91829 : CertTree := (.branch false t129357 [(2,t129358),(7,t129359),(8,t129360)])
theorem t91829_ok : checkTreeNode 12 85 11 [1,7,0,5,9,10,3,0,0,2,4] [] [] t91829 = true := by
  dsimp only [t91829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129357_ok,t129358_ok,t129359_ok,t129360_ok]
  decide +kernel
def t91828 : CertTree := (.branch false t129353 [(5,t129354),(7,t129355),(8,t129356)])
theorem t91828_ok : checkTreeNode 12 85 11 [1,7,10,5,9,0,3,0,0,2,4] [] [] t91828 = true := by
  dsimp only [t91828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129353_ok,t129354_ok,t129355_ok,t129356_ok]
  decide +kernel
def t91827 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91827_ok : checkTreeNode 12 85 11 [1,7,0,5,9,0,3,0,0,2,4] [10] [] t91827 = true := by
  decide +kernel
def t91826 : CertTree := (.conflictDup 1 3 8 11)
theorem t91826_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,3,0,10,2,4] [] [] t91826 = true := by
  decide +kernel
def t91825 : CertTree := (.branch false t129349 [(4,t129350),(5,t129351),(8,t129352)])
theorem t91825_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,3,10,0,2,4] [] [] t91825 = true := by
  dsimp only [t91825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129349_ok,t129350_ok,t129351_ok,t129352_ok]
  decide +kernel
def t91824 : CertTree := (.branch false t129345 [(4,t129346),(7,t129347),(8,t129348)])
theorem t91824_ok : checkTreeNode 12 85 11 [1,7,9,5,0,10,3,0,0,2,4] [] [] t91824 = true := by
  dsimp only [t91824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129345_ok,t129346_ok,t129347_ok,t129348_ok]
  decide +kernel
def t91823 : CertTree := (.branch false t129341 [(5,t129342),(7,t129343),(8,t129344)])
theorem t91823_ok : checkTreeNode 12 85 11 [1,7,9,5,10,0,3,0,0,2,4] [] [] t91823 = true := by
  dsimp only [t91823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129341_ok,t129342_ok,t129343_ok,t129344_ok]
  decide +kernel
def t91822 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t91822_ok : checkTreeNode 12 85 11 [1,7,9,5,0,0,3,0,0,2,4] [10] [] t91822 = true := by
  decide +kernel
def t55438 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55438_ok : checkTreeNode 12 85 10 [1,0,8,5,0,0,3,7,9,2,4] [] [] t55438 = true := by
  decide +kernel
def t55437 : CertTree := (.dual 9996 [(476,p 0x5cb4a05a4e2d262241481ca31a3082),(357,p 0x5cb4a05a4e2d2622394814a3122082),(1310,p 0xa1082)] [])
theorem t55437_ok : checkTreeNode 12 85 10 [1,0,8,5,0,9,3,7,0,2,4] [] [] t55437 = true := by
  decide +kernel
def t55436 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55436_ok : checkTreeNode 12 85 10 [1,0,8,5,9,0,3,7,0,2,4] [] [] t55436 = true := by
  decide +kernel
def t55435 : CertTree := (.conflictDup 0 2 6 8)
theorem t55435_ok : checkTreeNode 12 85 10 [1,9,8,5,0,0,3,7,0,2,4] [] [] t55435 = true := by
  decide +kernel
def t55434 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55434_ok : checkTreeNode 12 85 10 [1,0,8,5,0,0,3,7,0,2,4] [9] [] t55434 = true := by
  decide +kernel
def t55433 : CertTree := (.advance 6 8 t91854)
theorem t55433_ok : checkTreeNode 12 85 10 [1,8,0,5,0,0,3,7,0,2,4] [] [] t55433 = true := by
  dsimp only [t55433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91854_ok]
  decide +kernel
def t55432 : CertTree := (.dual 9998 [(833,p 0x2e5a0e29061e39481ca3122082),(834,p 0x421014a50a1082),(1666,p 0x14a50a1082)] [])
theorem t55432_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,3,0,9,2,4] [] [] t55432 = true := by
  decide +kernel
def t55431 : CertTree := (.dual 9996 [(476,p 0x5cb4a05a4e2d262241481ca31a3082),(357,p 0x5cb4a05a4e2d2622394814a3122082),(1310,p 0xa1082)] [])
theorem t55431_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,3,9,0,2,4] [] [] t55431 = true := by
  decide +kernel
def t55430 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55430_ok : checkTreeNode 12 85 10 [1,0,8,5,9,7,3,0,0,2,4] [] [] t55430 = true := by
  decide +kernel
def t55429 : CertTree := (.conflictDup 0 2 5 7)
theorem t55429_ok : checkTreeNode 12 85 10 [1,9,8,5,0,7,3,0,0,2,4] [] [] t55429 = true := by
  decide +kernel
def t55428 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55428_ok : checkTreeNode 12 85 10 [1,0,8,5,0,7,3,0,0,2,4] [9] [] t55428 = true := by
  decide +kernel
def t55427 : CertTree := (.advance 5 7 t91853)
theorem t55427_ok : checkTreeNode 12 85 10 [1,8,0,5,0,7,3,0,0,2,4] [] [] t55427 = true := by
  dsimp only [t55427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91853_ok]
  decide +kernel
def t55426 : CertTree := (.conflictDup 3 5 6 8)
theorem t55426_ok : checkTreeNode 12 85 10 [1,0,0,5,7,0,3,9,8,2,4] [] [] t55426 = true := by
  decide +kernel
def t55425 : CertTree := (.conflictDup 3 5 5 7)
theorem t55425_ok : checkTreeNode 12 85 10 [1,0,0,5,7,9,3,0,8,2,4] [] [] t55425 = true := by
  decide +kernel
def t55424 : CertTree := (.conflictDup 2 4 8 11)
theorem t55424_ok : checkTreeNode 12 85 10 [1,0,9,5,7,0,3,0,8,2,4] [] [] t55424 = true := by
  decide +kernel
def t55423 : CertTree := (.conflictDup 0 2 8 10)
theorem t55423_ok : checkTreeNode 12 85 10 [1,9,0,5,7,0,3,0,8,2,4] [] [] t55423 = true := by
  decide +kernel
def t55422 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t55422_ok : checkTreeNode 12 85 10 [1,0,0,5,7,0,3,0,8,2,4] [9] [] t55422 = true := by
  decide +kernel
def t55421 : CertTree := (.branch false t91848 [(2,t91849),(5,t91850),(7,t91851),(8,t91852)])
theorem t55421_ok : checkTreeNode 12 85 10 [1,8,0,5,7,0,3,0,0,2,4] [] [] t55421 = true := by
  dsimp only [t55421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91848_ok,t91849_ok,t91850_ok,t91851_ok,t91852_ok]
  decide +kernel
def t55420 : CertTree := (.conflictDup 6 8 8 10)
theorem t55420_ok : checkTreeNode 12 85 10 [1,0,7,5,0,0,3,8,9,2,4] [] [] t55420 = true := by
  decide +kernel
def t55419 : CertTree := (.conflictDup 2 4 5 7)
theorem t55419_ok : checkTreeNode 12 85 10 [1,0,7,5,0,9,3,8,0,2,4] [] [] t55419 = true := by
  decide +kernel
def t55418 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55418_ok : checkTreeNode 12 85 10 [1,0,7,5,9,0,3,8,0,2,4] [] [] t55418 = true := by
  decide +kernel
def t55417 : CertTree := (.advance 0 2 t91847)
theorem t55417_ok : checkTreeNode 12 85 10 [1,9,7,5,0,0,3,8,0,2,4] [] [] t55417 = true := by
  dsimp only [t55417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91847_ok]
  decide +kernel
def t55416 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t55416_ok : checkTreeNode 12 85 10 [1,0,7,5,0,0,3,8,0,2,4] [9] [] t55416 = true := by
  decide +kernel
def t55415 : CertTree := (.conflictDup 5 7 8 10)
theorem t55415_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,3,0,9,2,4] [] [] t55415 = true := by
  decide +kernel
def t55414 : CertTree := (.conflictDup 2 4 6 8)
theorem t55414_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,3,9,0,2,4] [] [] t55414 = true := by
  decide +kernel
def t55413 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t55413_ok : checkTreeNode 12 85 10 [1,0,7,5,9,8,3,0,0,2,4] [] [] t55413 = true := by
  decide +kernel
def t55412 : CertTree := (.dual 3 [(1,p 0xba2420e21061a2948)] [])
theorem t55412_ok : checkTreeNode 12 85 10 [1,9,7,5,0,8,3,0,0,2,4] [] [] t55412 = true := by
  decide +kernel
def t55411 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t55411_ok : checkTreeNode 12 85 10 [1,0,7,5,0,8,3,0,0,2,4] [9] [] t55411 = true := by
  decide +kernel
def t55410 : CertTree := (.branch false t91842 [(2,t91843),(4,t91844),(5,t91845),(7,t91846)])
theorem t55410_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,3,0,9,2,4] [] [] t55410 = true := by
  dsimp only [t55410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91842_ok,t91843_ok,t91844_ok,t91845_ok,t91846_ok]
  decide +kernel
def t55409 : CertTree := (.branch false t91837 [(2,t91838),(4,t91839),(5,t91840),(8,t91841)])
theorem t55409_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,3,9,0,2,4] [] [] t55409 = true := by
  dsimp only [t55409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91837_ok,t91838_ok,t91839_ok,t91840_ok,t91841_ok]
  decide +kernel
def t55408 : CertTree := (.branch false t91832 [(2,t91833),(4,t91834),(7,t91835),(8,t91836)])
theorem t55408_ok : checkTreeNode 12 85 10 [1,7,0,5,0,9,3,0,0,2,4] [] [] t55408 = true := by
  dsimp only [t55408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91832_ok,t91833_ok,t91834_ok,t91835_ok,t91836_ok]
  decide +kernel
def t55407 : CertTree := (.branch false t91827 [(2,t91828),(5,t91829),(7,t91830),(8,t91831)])
theorem t55407_ok : checkTreeNode 12 85 10 [1,7,0,5,9,0,3,0,0,2,4] [] [] t55407 = true := by
  dsimp only [t55407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91827_ok,t91828_ok,t91829_ok,t91830_ok,t91831_ok]
  decide +kernel
def t55406 : CertTree := (.branch false t91822 [(4,t91823),(5,t91824),(7,t91825),(8,t91826)])
theorem t55406_ok : checkTreeNode 12 85 10 [1,7,9,5,0,0,3,0,0,2,4] [] [] t55406 = true := by
  dsimp only [t55406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91822_ok,t91823_ok,t91824_ok,t91825_ok,t91826_ok]
  decide +kernel
def t55405 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t55405_ok : checkTreeNode 12 85 10 [1,7,0,5,0,0,3,0,0,2,4] [9] [] t55405 = true := by
  decide +kernel
def t29654 : CertTree := (.conflictDup 6 8 8 10)
theorem t29654_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,3,7,8,2,4] [] [] t29654 = true := by
  decide +kernel
def t29653 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29653_ok : checkTreeNode 12 85 9 [1,0,0,5,0,8,3,7,0,2,4] [] [] t29653 = true := by
  decide +kernel
def t29652 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29652_ok : checkTreeNode 12 85 9 [1,0,0,5,8,0,3,7,0,2,4] [] [] t29652 = true := by
  decide +kernel
def t29651 : CertTree := (.branch false t55434 [(1,t55435),(4,t55436),(5,t55437),(8,t55438)])
theorem t29651_ok : checkTreeNode 12 85 9 [1,0,8,5,0,0,3,7,0,2,4] [] [] t29651 = true := by
  dsimp only [t29651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55434_ok,t55435_ok,t55436_ok,t55437_ok,t55438_ok]
  decide +kernel
def t29650 : CertTree := (.advance 0 2 t55433)
theorem t29650_ok : checkTreeNode 12 85 9 [1,8,0,5,0,0,3,7,0,2,4] [] [] t29650 = true := by
  dsimp only [t29650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55433_ok]
  decide +kernel
def t29649 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t29649_ok : checkTreeNode 12 85 9 [1,0,0,5,0,0,3,7,0,2,4] [8] [] t29649 = true := by
  decide +kernel
def t29648 : CertTree := (.conflictDup 5 7 8 10)
theorem t29648_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,3,0,8,2,4] [] [] t29648 = true := by
  decide +kernel
def t29647 : CertTree := (.dual 9999 [(556,p 0xb96940b49c5a4c4482907962882),(277,p 0xb96940b49c5a4c4482906922082),(1667,p 0x38a1082)] [])
theorem t29647_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,3,8,0,2,4] [] [] t29647 = true := by
  decide +kernel
def t29646 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29646_ok : checkTreeNode 12 85 9 [1,0,0,5,8,7,3,0,0,2,4] [] [] t29646 = true := by
  decide +kernel
def t29645 : CertTree := (.branch false t55428 [(1,t55429),(4,t55430),(7,t55431),(8,t55432)])
theorem t29645_ok : checkTreeNode 12 85 9 [1,0,8,5,0,7,3,0,0,2,4] [] [] t29645 = true := by
  dsimp only [t29645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55428_ok,t55429_ok,t55430_ok,t55431_ok,t55432_ok]
  decide +kernel
def t29644 : CertTree := (.advance 0 2 t55427)
theorem t29644_ok : checkTreeNode 12 85 9 [1,8,0,5,0,7,3,0,0,2,4] [] [] t29644 = true := by
  dsimp only [t29644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55427_ok]
  decide +kernel
def t29643 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t29643_ok : checkTreeNode 12 85 9 [1,0,0,5,0,7,3,0,0,2,4] [8] [] t29643 = true := by
  decide +kernel
def t29642 : CertTree := (.branch false t55422 [(1,t55423),(2,t55424),(5,t55425),(7,t55426)])
theorem t29642_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,3,0,8,2,4] [] [] t29642 = true := by
  dsimp only [t29642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55422_ok,t55423_ok,t55424_ok,t55425_ok,t55426_ok]
  decide +kernel
def t29641 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29641_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,3,8,0,2,4] [] [] t29641 = true := by
  decide +kernel
def t29640 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29640_ok : checkTreeNode 12 85 9 [1,0,0,5,7,8,3,0,0,2,4] [] [] t29640 = true := by
  decide +kernel
def t29639 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29639_ok : checkTreeNode 12 85 9 [1,0,8,5,7,0,3,0,0,2,4] [] [] t29639 = true := by
  decide +kernel
def t29638 : CertTree := (.advance 0 2 t55421)
theorem t29638_ok : checkTreeNode 12 85 9 [1,8,0,5,7,0,3,0,0,2,4] [] [] t29638 = true := by
  dsimp only [t29638, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55421_ok]
  decide +kernel
def t29637 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t29637_ok : checkTreeNode 12 85 9 [1,0,0,5,7,0,3,0,0,2,4] [8] [] t29637 = true := by
  decide +kernel
def t29636 : CertTree := (.dual 10000 [(294,p 0x5cb41c99e39481ca3162882),(588,p 0x5cb41c89e394818a3122082),(883,p 0x22420e3cb14a40e1882),(294,p 0xf14a50a1082)] [])
theorem t29636_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,3,0,8,2,4] [] [] t29636 = true := by
  decide +kernel
def t29635 : CertTree := (.branch false t55416 [(1,t55417),(4,t55418),(5,t55419),(8,t55420)])
theorem t29635_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,3,8,0,2,4] [] [] t29635 = true := by
  dsimp only [t29635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55416_ok,t55417_ok,t55418_ok,t55419_ok,t55420_ok]
  decide +kernel
def t29634 : CertTree := (.branch false t55411 [(1,t55412),(4,t55413),(7,t55414),(8,t55415)])
theorem t29634_ok : checkTreeNode 12 85 9 [1,0,7,5,0,8,3,0,0,2,4] [] [] t29634 = true := by
  dsimp only [t29634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55411_ok,t55412_ok,t55413_ok,t55414_ok,t55415_ok]
  decide +kernel
def t29633 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29633_ok : checkTreeNode 12 85 9 [1,0,7,5,8,0,3,0,0,2,4] [] [] t29633 = true := by
  decide +kernel
def t29632 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t29632_ok : checkTreeNode 12 85 9 [1,8,7,5,0,0,3,0,0,2,4] [] [] t29632 = true := by
  decide +kernel
def t29631 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t29631_ok : checkTreeNode 12 85 9 [1,0,7,5,0,0,3,0,0,2,4] [8] [] t29631 = true := by
  decide +kernel
def t29630 : CertTree := (.branch false t55405 [(2,t55406),(4,t55407),(5,t55408),(7,t55409),(8,t55410)])
theorem t29630_ok : checkTreeNode 12 85 9 [1,7,0,5,0,0,3,0,0,2,4] [] [] t29630 = true := by
  dsimp only [t29630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55405_ok,t55406_ok,t55407_ok,t55408_ok,t55409_ok,t55410_ok]
  decide +kernel
def t15100 : CertTree := (.dual 10000 [(1111,p 0xb9683913c72905922082),(556,p 0xf2c529048a1082),(1111,p 0x34529438a1082)] [])
theorem t15100_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,0,7,2,4] [] [] t15100 = true := by
  decide +kernel
def t15099 : CertTree := (.branch false t29649 [(1,t29650),(2,t29651),(4,t29652),(5,t29653),(8,t29654)])
theorem t15099_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,7,0,2,4] [] [] t15099 = true := by
  dsimp only [t15099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29649_ok,t29650_ok,t29651_ok,t29652_ok,t29653_ok,t29654_ok]
  decide +kernel
def t15098 : CertTree := (.branch false t29643 [(1,t29644),(2,t29645),(4,t29646),(7,t29647),(8,t29648)])
theorem t15098_ok : checkTreeNode 12 85 8 [1,0,0,5,0,7,3,0,0,2,4] [] [] t15098 = true := by
  dsimp only [t15098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29643_ok,t29644_ok,t29645_ok,t29646_ok,t29647_ok,t29648_ok]
  decide +kernel
def t15097 : CertTree := (.branch false t29637 [(1,t29638),(2,t29639),(5,t29640),(7,t29641),(8,t29642)])
theorem t15097_ok : checkTreeNode 12 85 8 [1,0,0,5,7,0,3,0,0,2,4] [] [] t15097 = true := by
  dsimp only [t15097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29637_ok,t29638_ok,t29639_ok,t29640_ok,t29641_ok,t29642_ok]
  decide +kernel
def t15096 : CertTree := (.branch false t29631 [(1,t29632),(4,t29633),(5,t29634),(7,t29635),(8,t29636)])
theorem t15096_ok : checkTreeNode 12 85 8 [1,0,7,5,0,0,3,0,0,2,4] [] [] t15096 = true := by
  dsimp only [t15096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29631_ok,t29632_ok,t29633_ok,t29634_ok,t29635_ok,t29636_ok]
  decide +kernel
def t15095 : CertTree := (.advance 0 2 t29630)
theorem t15095_ok : checkTreeNode 12 85 8 [1,7,0,5,0,0,3,0,0,2,4] [] [] t15095 = true := by
  dsimp only [t15095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29630_ok]
  decide +kernel
def t15094 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t15094_ok : checkTreeNode 12 85 8 [1,0,0,5,0,0,3,0,0,2,4] [7] [] t15094 = true := by
  decide +kernel
def t7102 : CertTree := (.branch false t15094 [(1,t15095),(2,t15096),(4,t15097),(5,t15098),(7,t15099),(8,t15100)])
theorem t7102_ok : checkTreeNode 12 85 7 [1,0,0,5,0,0,3,0,0,2,4] [] [] t7102 = true := by
  dsimp only [t7102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15094_ok,t15095_ok,t15096_ok,t15097_ok,t15098_ok,t15099_ok,t15100_ok]
  decide +kernel
def t2779 : CertTree := (.advance 9 11 t7102)
theorem t2779_ok : checkTreeNode 12 85 6 [1,0,0,5,0,0,3,0,0,2,4] [] [] t2779 = true := by
  dsimp only [t2779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7102_ok]
  decide +kernel
end Pure12L85
