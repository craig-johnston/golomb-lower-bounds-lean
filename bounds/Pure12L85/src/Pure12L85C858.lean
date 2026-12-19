import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209880 : CertTree := (.conflictDup 1 3 8 10)
theorem t209880_ok : checkTreeNode 12 85 16 [1,8,10,14,12,4,7,6,15,3,2] [] [] t209880 = true := by
  decide +kernel
def t209879 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209879_ok : checkTreeNode 12 85 16 [1,8,10,14,12,4,7,6,0,3,2] [15] [] t209879 = true := by
  decide +kernel
def t206864 : CertTree := (.conflictDup 1 4 7 9)
theorem t206864_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,4,8,14,3,2] [] [] t206864 = true := by
  decide +kernel
def t206863 : CertTree := (.conflictDup 3 5 5 7)
theorem t206863_ok : checkTreeNode 12 85 15 [1,9,6,7,11,14,4,8,0,3,2] [] [] t206863 = true := by
  decide +kernel
def t206862 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206862_ok : checkTreeNode 12 85 15 [1,9,6,7,11,0,4,8,0,3,2] [14] [] t206862 = true := by
  decide +kernel
def t206819 : CertTree := (.conflictDup 5 8 8 10)
theorem t206819_ok : checkTreeNode 12 85 15 [1,9,0,8,12,4,7,6,14,3,2] [] [] t206819 = true := by
  decide +kernel
def t206818 : CertTree := (.conflictDup 1 3 4 7)
theorem t206818_ok : checkTreeNode 12 85 15 [1,9,14,8,12,4,7,6,0,3,2] [] [] t206818 = true := by
  decide +kernel
def t206817 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206817_ok : checkTreeNode 12 85 15 [1,9,0,8,12,4,7,6,0,3,2] [14] [] t206817 = true := by
  decide +kernel
def t206816 : CertTree := (.conflictDup 5 8 8 10)
theorem t206816_ok : checkTreeNode 12 85 15 [1,9,12,8,0,4,7,6,14,3,2] [] [] t206816 = true := by
  decide +kernel
def t206815 : CertTree := (.conflictDup 0 3 3 5)
theorem t206815_ok : checkTreeNode 12 85 15 [1,9,12,8,14,4,7,6,0,3,2] [] [] t206815 = true := by
  decide +kernel
def t206814 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206814_ok : checkTreeNode 12 85 15 [1,9,12,8,0,4,7,6,0,3,2] [14] [] t206814 = true := by
  decide +kernel
def t206813 : CertTree := (.conflictDup 5 8 8 10)
theorem t206813_ok : checkTreeNode 12 85 15 [1,8,0,10,12,4,7,6,14,3,2] [] [] t206813 = true := by
  decide +kernel
def t206812 : CertTree := (.conflictDup 0 3 4 7)
theorem t206812_ok : checkTreeNode 12 85 15 [1,8,14,10,12,4,7,6,0,3,2] [] [] t206812 = true := by
  decide +kernel
def t206811 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206811_ok : checkTreeNode 12 85 15 [1,8,0,10,12,4,7,6,0,3,2] [14] [] t206811 = true := by
  decide +kernel
def t206810 : CertTree := (.conflictDup 5 8 8 10)
theorem t206810_ok : checkTreeNode 12 85 15 [1,8,12,10,0,4,7,6,14,3,2] [] [] t206810 = true := by
  decide +kernel
def t206809 : CertTree := (.conflictDup 0 4 4 8)
theorem t206809_ok : checkTreeNode 12 85 15 [1,8,12,10,14,4,7,6,0,3,2] [] [] t206809 = true := by
  decide +kernel
def t206808 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206808_ok : checkTreeNode 12 85 15 [1,8,12,10,0,4,7,6,0,3,2] [14] [] t206808 = true := by
  decide +kernel
def t206807 : CertTree := (.conflictDup 0 3 8 11)
theorem t206807_ok : checkTreeNode 12 85 15 [1,8,10,0,12,4,7,6,14,3,2] [] [] t206807 = true := by
  decide +kernel
def t206806 : CertTree := (.branch false t209879 [(8,t209880)])
theorem t206806_ok : checkTreeNode 12 85 15 [1,8,10,14,12,4,7,6,0,3,2] [] [] t206806 = true := by
  dsimp only [t206806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209879_ok,t209880_ok]
  decide +kernel
def t206805 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206805_ok : checkTreeNode 12 85 15 [1,8,10,0,12,4,7,6,0,3,2] [14] [] t206805 = true := by
  decide +kernel
def t206804 : CertTree := (.conflictDup 0 3 8 11)
theorem t206804_ok : checkTreeNode 12 85 15 [1,8,10,12,0,4,7,6,14,3,2] [] [] t206804 = true := by
  decide +kernel
def t206803 : CertTree := (.conflictDup 0 4 4 8)
theorem t206803_ok : checkTreeNode 12 85 15 [1,8,10,12,14,4,7,6,0,3,2] [] [] t206803 = true := by
  decide +kernel
def t206802 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206802_ok : checkTreeNode 12 85 15 [1,8,10,12,0,4,7,6,0,3,2] [14] [] t206802 = true := by
  decide +kernel
def t198020 : CertTree := (.branch false t206862 [(5,t206863),(8,t206864)])
theorem t198020_ok : checkTreeNode 12 85 14 [1,9,6,7,11,0,4,8,0,3,2] [] [] t198020 = true := by
  dsimp only [t198020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206862_ok,t206863_ok,t206864_ok]
  decide +kernel
def t197896 : CertTree := (.branch false t206817 [(2,t206818),(8,t206819)])
theorem t197896_ok : checkTreeNode 12 85 14 [1,9,0,8,12,4,7,6,0,3,2] [] [] t197896 = true := by
  dsimp only [t197896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206817_ok,t206818_ok,t206819_ok]
  decide +kernel
def t197895 : CertTree := (.branch false t206814 [(4,t206815),(8,t206816)])
theorem t197895_ok : checkTreeNode 12 85 14 [1,9,12,8,0,4,7,6,0,3,2] [] [] t197895 = true := by
  dsimp only [t197895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206814_ok,t206815_ok,t206816_ok]
  decide +kernel
def t197894 : CertTree := (.branch false t206811 [(2,t206812),(8,t206813)])
theorem t197894_ok : checkTreeNode 12 85 14 [1,8,0,10,12,4,7,6,0,3,2] [] [] t197894 = true := by
  dsimp only [t197894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206811_ok,t206812_ok,t206813_ok]
  decide +kernel
def t197893 : CertTree := (.branch false t206808 [(4,t206809),(8,t206810)])
theorem t197893_ok : checkTreeNode 12 85 14 [1,8,12,10,0,4,7,6,0,3,2] [] [] t197893 = true := by
  dsimp only [t197893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206808_ok,t206809_ok,t206810_ok]
  decide +kernel
def t197892 : CertTree := (.branch false t206805 [(3,t206806),(8,t206807)])
theorem t197892_ok : checkTreeNode 12 85 14 [1,8,10,0,12,4,7,6,0,3,2] [] [] t197892 = true := by
  dsimp only [t197892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206805_ok,t206806_ok,t206807_ok]
  decide +kernel
def t197891 : CertTree := (.branch false t206802 [(4,t206803),(8,t206804)])
theorem t197891_ok : checkTreeNode 12 85 14 [1,8,10,12,0,4,7,6,0,3,2] [] [] t197891 = true := by
  dsimp only [t197891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206802_ok,t206803_ok,t206804_ok]
  decide +kernel
def t197890 : CertTree := (.conflictDup 6 8 8 11)
theorem t197890_ok : checkTreeNode 12 85 14 [1,9,0,8,7,4,12,6,13,3,2] [] [] t197890 = true := by
  decide +kernel
def t197889 : CertTree := (.conflictDup 1 3 5 8)
theorem t197889_ok : checkTreeNode 12 85 14 [1,9,13,8,7,4,12,6,0,3,2] [] [] t197889 = true := by
  decide +kernel
def t197888 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197888_ok : checkTreeNode 12 85 14 [1,9,0,8,7,4,12,6,0,3,2] [13] [] t197888 = true := by
  decide +kernel
def t197887 : CertTree := (.conflictDup 0 3 7 10)
theorem t197887_ok : checkTreeNode 12 85 14 [1,9,12,8,7,4,0,6,13,3,2] [] [] t197887 = true := by
  decide +kernel
def t197886 : CertTree := (.conflictDup 3 6 6 8)
theorem t197886_ok : checkTreeNode 12 85 14 [1,9,12,8,7,4,13,6,0,3,2] [] [] t197886 = true := by
  decide +kernel
def t197885 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197885_ok : checkTreeNode 12 85 14 [1,9,12,8,7,4,0,6,0,3,2] [13] [] t197885 = true := by
  decide +kernel
def t197884 : CertTree := (.conflictDup 0 3 8 11)
theorem t197884_ok : checkTreeNode 12 85 14 [1,9,8,12,7,4,0,6,13,3,2] [] [] t197884 = true := by
  decide +kernel
def t197883 : CertTree := (.conflictDup 3 5 6 8)
theorem t197883_ok : checkTreeNode 12 85 14 [1,9,8,12,7,4,13,6,0,3,2] [] [] t197883 = true := by
  decide +kernel
def t197882 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197882_ok : checkTreeNode 12 85 14 [1,9,8,12,7,4,0,6,0,3,2] [13] [] t197882 = true := by
  decide +kernel
def t197881 : CertTree := (.conflictDup 6 8 8 10)
theorem t197881_ok : checkTreeNode 12 85 14 [1,8,0,12,7,4,10,6,13,3,2] [] [] t197881 = true := by
  decide +kernel
def t197880 : CertTree := (.conflictDup 1 3 4 7)
theorem t197880_ok : checkTreeNode 12 85 14 [1,8,13,12,7,4,10,6,0,3,2] [] [] t197880 = true := by
  decide +kernel
def t197879 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197879_ok : checkTreeNode 12 85 14 [1,8,0,12,7,4,10,6,0,3,2] [13] [] t197879 = true := by
  decide +kernel
def t197878 : CertTree := (.conflictDup 6 8 8 11)
theorem t197878_ok : checkTreeNode 12 85 14 [1,8,0,10,7,4,12,6,13,3,2] [] [] t197878 = true := by
  decide +kernel
def t197877 : CertTree := (.conflictDup 0 3 5 8)
theorem t197877_ok : checkTreeNode 12 85 14 [1,8,13,10,7,4,12,6,0,3,2] [] [] t197877 = true := by
  decide +kernel
def t197876 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197876_ok : checkTreeNode 12 85 14 [1,8,0,10,7,4,12,6,0,3,2] [13] [] t197876 = true := by
  decide +kernel
def t197875 : CertTree := (.conflictDup 5 8 8 11)
theorem t197875_ok : checkTreeNode 12 85 14 [1,10,9,7,0,4,8,6,13,3,2] [] [] t197875 = true := by
  decide +kernel
def t197874 : CertTree := (.conflictDup 0 3 3 5)
theorem t197874_ok : checkTreeNode 12 85 14 [1,10,9,7,13,4,8,6,0,3,2] [] [] t197874 = true := by
  decide +kernel
def t197873 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197873_ok : checkTreeNode 12 85 14 [1,10,9,7,0,4,8,6,0,3,2] [13] [] t197873 = true := by
  decide +kernel
def t197872 : CertTree := (.conflictDup 5 7 7 9)
theorem t197872_ok : checkTreeNode 12 85 14 [1,9,0,7,8,4,13,6,11,3,2] [] [] t197872 = true := by
  decide +kernel
def t197871 : CertTree := (.conflictDup 1 3 7 11)
theorem t197871_ok : checkTreeNode 12 85 14 [1,9,13,7,8,4,0,6,11,3,2] [] [] t197871 = true := by
  decide +kernel
def t197870 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197870_ok : checkTreeNode 12 85 14 [1,9,0,7,8,4,0,6,11,3,2] [13] [] t197870 = true := by
  decide +kernel
def t197869 : CertTree := (.conflictDup 2 4 8 11)
theorem t197869_ok : checkTreeNode 12 85 14 [1,9,11,7,8,4,0,6,13,3,2] [] [] t197869 = true := by
  decide +kernel
def t197868 : CertTree := (.conflictDup 3 6 6 8)
theorem t197868_ok : checkTreeNode 12 85 14 [1,9,11,7,8,4,13,6,0,3,2] [] [] t197868 = true := by
  decide +kernel
def t197867 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197867_ok : checkTreeNode 12 85 14 [1,9,11,7,8,4,0,6,0,3,2] [13] [] t197867 = true := by
  decide +kernel
def t178614 : CertTree := (.advance 2 4 t198020)
theorem t178614_ok : checkTreeNode 12 85 13 [1,9,6,7,11,0,4,8,0,3,2] [] [] t178614 = true := by
  dsimp only [t178614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198020_ok]
  decide +kernel
def t178613 : CertTree := (.conflictDup 6 8 8 10)
theorem t178613_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,4,11,12,3,2] [] [] t178613 = true := by
  decide +kernel
def t178612 : CertTree := (.conflictDup 2 4 5 7)
theorem t178612_ok : checkTreeNode 12 85 13 [1,7,6,10,9,12,4,11,0,3,2] [] [] t178612 = true := by
  decide +kernel
def t178611 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t178611_ok : checkTreeNode 12 85 13 [1,7,6,10,9,0,4,11,0,3,2] [12] [] t178611 = true := by
  decide +kernel
def t178466 : CertTree := (.conflictDup 5 8 8 11)
theorem t178466_ok : checkTreeNode 12 85 13 [1,9,0,8,0,4,7,6,12,3,2] [] [] t178466 = true := by
  decide +kernel
def t178465 : CertTree := (.advance 6 8 t197896)
theorem t178465_ok : checkTreeNode 12 85 13 [1,9,0,8,12,4,7,6,0,3,2] [] [] t178465 = true := by
  dsimp only [t178465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197896_ok]
  decide +kernel
def t178464 : CertTree := (.advance 6 8 t197895)
theorem t178464_ok : checkTreeNode 12 85 13 [1,9,12,8,0,4,7,6,0,3,2] [] [] t178464 = true := by
  dsimp only [t178464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197895_ok]
  decide +kernel
def t178463 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178463_ok : checkTreeNode 12 85 13 [1,9,0,8,0,4,7,6,0,3,2] [12] [] t178463 = true := by
  decide +kernel
def t178462 : CertTree := (.conflictDup 5 8 8 11)
theorem t178462_ok : checkTreeNode 12 85 13 [1,8,0,0,10,4,7,6,12,3,2] [] [] t178462 = true := by
  decide +kernel
def t178461 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c34418820c2),(3334,p 0x18c6)] [])
theorem t178461_ok : checkTreeNode 12 85 13 [1,8,0,12,10,4,7,6,0,3,2] [] [] t178461 = true := by
  decide +kernel
def t178460 : CertTree := (.conflictDup 0 3 4 7)
theorem t178460_ok : checkTreeNode 12 85 13 [1,8,12,0,10,4,7,6,0,3,2] [] [] t178460 = true := by
  decide +kernel
def t178459 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178459_ok : checkTreeNode 12 85 13 [1,8,0,0,10,4,7,6,0,3,2] [12] [] t178459 = true := by
  decide +kernel
def t178458 : CertTree := (.conflictDup 5 8 8 11)
theorem t178458_ok : checkTreeNode 12 85 13 [1,8,0,10,0,4,7,6,12,3,2] [] [] t178458 = true := by
  decide +kernel
def t178457 : CertTree := (.advance 6 8 t197894)
theorem t178457_ok : checkTreeNode 12 85 13 [1,8,0,10,12,4,7,6,0,3,2] [] [] t178457 = true := by
  dsimp only [t178457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197894_ok]
  decide +kernel
def t178456 : CertTree := (.advance 6 8 t197893)
theorem t178456_ok : checkTreeNode 12 85 13 [1,8,12,10,0,4,7,6,0,3,2] [] [] t178456 = true := by
  dsimp only [t178456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197893_ok]
  decide +kernel
def t178455 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t178455_ok : checkTreeNode 12 85 13 [1,8,0,10,0,4,7,6,0,3,2] [12] [] t178455 = true := by
  decide +kernel
def t178454 : CertTree := (.conflictDup 5 8 8 11)
theorem t178454_ok : checkTreeNode 12 85 13 [1,8,10,0,0,4,7,6,12,3,2] [] [] t178454 = true := by
  decide +kernel
def t178453 : CertTree := (.advance 6 8 t197892)
theorem t178453_ok : checkTreeNode 12 85 13 [1,8,10,0,12,4,7,6,0,3,2] [] [] t178453 = true := by
  dsimp only [t178453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197892_ok]
  decide +kernel
def t178452 : CertTree := (.advance 6 8 t197891)
theorem t178452_ok : checkTreeNode 12 85 13 [1,8,10,12,0,4,7,6,0,3,2] [] [] t178452 = true := by
  dsimp only [t178452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197891_ok]
  decide +kernel
def t178451 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t178451_ok : checkTreeNode 12 85 13 [1,8,10,0,0,4,7,6,0,3,2] [12] [] t178451 = true := by
  decide +kernel
def t178450 : CertTree := (.conflictDup 3 5 8 10)
theorem t178450_ok : checkTreeNode 12 85 13 [1,9,0,8,7,4,0,6,12,3,2] [] [] t178450 = true := by
  decide +kernel
def t178449 : CertTree := (.branch false t197888 [(2,t197889),(8,t197890)])
theorem t178449_ok : checkTreeNode 12 85 13 [1,9,0,8,7,4,12,6,0,3,2] [] [] t178449 = true := by
  dsimp only [t178449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197888_ok,t197889_ok,t197890_ok]
  decide +kernel
def t178448 : CertTree := (.branch false t197885 [(6,t197886),(8,t197887)])
theorem t178448_ok : checkTreeNode 12 85 13 [1,9,12,8,7,4,0,6,0,3,2] [] [] t178448 = true := by
  dsimp only [t178448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197885_ok,t197886_ok,t197887_ok]
  decide +kernel
def t178447 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178447_ok : checkTreeNode 12 85 13 [1,9,0,8,7,4,0,6,0,3,2] [12] [] t178447 = true := by
  decide +kernel
def t178446 : CertTree := (.conflictDup 1 3 8 11)
theorem t178446_ok : checkTreeNode 12 85 13 [1,9,8,0,7,4,0,6,12,3,2] [] [] t178446 = true := by
  decide +kernel
def t178445 : CertTree := (.conflictDup 0 3 6 8)
theorem t178445_ok : checkTreeNode 12 85 13 [1,9,8,0,7,4,12,6,0,3,2] [] [] t178445 = true := by
  decide +kernel
def t178444 : CertTree := (.branch false t197882 [(6,t197883),(8,t197884)])
theorem t178444_ok : checkTreeNode 12 85 13 [1,9,8,12,7,4,0,6,0,3,2] [] [] t178444 = true := by
  dsimp only [t178444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197882_ok,t197883_ok,t197884_ok]
  decide +kernel
def t178443 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178443_ok : checkTreeNode 12 85 13 [1,9,8,0,7,4,0,6,0,3,2] [12] [] t178443 = true := by
  decide +kernel
def t178442 : CertTree := (.conflictDup 4 7 7 10)
theorem t178442_ok : checkTreeNode 12 85 13 [1,8,0,0,7,4,10,6,12,3,2] [] [] t178442 = true := by
  decide +kernel
def t178441 : CertTree := (.branch false t197879 [(2,t197880),(8,t197881)])
theorem t178441_ok : checkTreeNode 12 85 13 [1,8,0,12,7,4,10,6,0,3,2] [] [] t178441 = true := by
  dsimp only [t178441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197879_ok,t197880_ok,t197881_ok]
  decide +kernel
def t178440 : CertTree := (.conflictDup 1 3 5 8)
theorem t178440_ok : checkTreeNode 12 85 13 [1,8,12,0,7,4,10,6,0,3,2] [] [] t178440 = true := by
  decide +kernel
def t178439 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t178439_ok : checkTreeNode 12 85 13 [1,8,0,0,7,4,10,6,0,3,2] [12] [] t178439 = true := by
  decide +kernel
def t178438 : CertTree := (.conflictDup 3 5 8 11)
theorem t178438_ok : checkTreeNode 12 85 13 [1,8,0,10,7,4,0,6,12,3,2] [] [] t178438 = true := by
  decide +kernel
def t178437 : CertTree := (.branch false t197876 [(2,t197877),(8,t197878)])
theorem t178437_ok : checkTreeNode 12 85 13 [1,8,0,10,7,4,12,6,0,3,2] [] [] t178437 = true := by
  dsimp only [t178437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197876_ok,t197877_ok,t197878_ok]
  decide +kernel
def t178436 : CertTree := (.conflictDup 0 3 3 6)
theorem t178436_ok : checkTreeNode 12 85 13 [1,8,12,10,7,4,0,6,0,3,2] [] [] t178436 = true := by
  decide +kernel
def t178435 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t178435_ok : checkTreeNode 12 85 13 [1,8,0,10,7,4,0,6,0,3,2] [12] [] t178435 = true := by
  decide +kernel
def t178434 : CertTree := (.conflictDup 1 3 7 9)
theorem t178434_ok : checkTreeNode 12 85 13 [1,8,10,0,7,4,0,6,12,3,2] [] [] t178434 = true := by
  decide +kernel
def t178433 : CertTree := (.conflictDup 1 3 6 8)
theorem t178433_ok : checkTreeNode 12 85 13 [1,8,10,0,7,4,12,6,0,3,2] [] [] t178433 = true := by
  decide +kernel
def t178432 : CertTree := (.conflictDup 0 3 3 5)
theorem t178432_ok : checkTreeNode 12 85 13 [1,8,10,12,7,4,0,6,0,3,2] [] [] t178432 = true := by
  decide +kernel
def t178431 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178431_ok : checkTreeNode 12 85 13 [1,8,10,0,7,4,0,6,0,3,2] [12] [] t178431 = true := by
  decide +kernel
def t178430 : CertTree := (.branch false t197873 [(4,t197874),(8,t197875)])
theorem t178430_ok : checkTreeNode 12 85 13 [1,10,9,7,0,4,8,6,0,3,2] [] [] t178430 = true := by
  dsimp only [t178430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197873_ok,t197874_ok,t197875_ok]
  decide +kernel
def t178429 : CertTree := (.branch false t197870 [(2,t197871),(6,t197872)])
theorem t178429_ok : checkTreeNode 12 85 13 [1,9,0,7,8,4,0,6,11,3,2] [] [] t178429 = true := by
  dsimp only [t178429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197870_ok,t197871_ok,t197872_ok]
  decide +kernel
def t178428 : CertTree := (.branch false t197867 [(6,t197868),(8,t197869)])
theorem t178428_ok : checkTreeNode 12 85 13 [1,9,11,7,8,4,0,6,0,3,2] [] [] t178428 = true := by
  dsimp only [t178428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197867_ok,t197868_ok,t197869_ok]
  decide +kernel
def t178427 : CertTree := (.conflictDup 4 6 8 10)
theorem t178427_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,10,6,12,3,2] [] [] t178427 = true := by
  decide +kernel
def t178426 : CertTree := (.conflictDup 1 3 5 8)
theorem t178426_ok : checkTreeNode 12 85 13 [1,8,12,7,11,4,10,6,0,3,2] [] [] t178426 = true := by
  decide +kernel
def t178425 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t178425_ok : checkTreeNode 12 85 13 [1,8,0,7,11,4,10,6,0,3,2] [12] [] t178425 = true := by
  decide +kernel
def t178424 : CertTree := (.conflictDup 3 5 8 11)
theorem t178424_ok : checkTreeNode 12 85 13 [1,8,11,7,10,4,0,6,12,3,2] [] [] t178424 = true := by
  decide +kernel
def t178423 : CertTree := (.conflictDup 2 4 6 8)
theorem t178423_ok : checkTreeNode 12 85 13 [1,8,11,7,10,4,12,6,0,3,2] [] [] t178423 = true := by
  decide +kernel
def t178422 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178422_ok : checkTreeNode 12 85 13 [1,8,11,7,10,4,0,6,0,3,2] [12] [] t178422 = true := by
  decide +kernel
def t146015 : CertTree := (.conflictDup 0 3 8 11)
theorem t146015_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,4,8,11,3,2] [] [] t146015 = true := by
  decide +kernel
def t146014 : CertTree := (.conflictDup 0 4 5 8)
theorem t146014_ok : checkTreeNode 12 85 12 [1,9,6,7,0,11,4,8,0,3,2] [] [] t146014 = true := by
  decide +kernel
def t146013 : CertTree := (.advance 6 8 t178614)
theorem t146013_ok : checkTreeNode 12 85 12 [1,9,6,7,11,0,4,8,0,3,2] [] [] t146013 = true := by
  dsimp only [t146013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178614_ok]
  decide +kernel
def t146012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146012_ok : checkTreeNode 12 85 12 [1,9,6,7,0,0,4,8,0,3,2] [11] [] t146012 = true := by
  decide +kernel
def t146011 : CertTree := (.conflictDup 0 3 8 11)
theorem t146011_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,4,0,11,3,2] [] [] t146011 = true := by
  decide +kernel
def t146010 : CertTree := (.conflictDup 1 3 6 8)
theorem t146010_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,4,11,0,3,2] [] [] t146010 = true := by
  decide +kernel
def t146009 : CertTree := (.conflictDup 0 4 4 7)
theorem t146009_ok : checkTreeNode 12 85 12 [1,9,6,7,11,8,4,0,0,3,2] [] [] t146009 = true := by
  decide +kernel
def t146008 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t146008_ok : checkTreeNode 12 85 12 [1,9,6,7,0,8,4,0,0,3,2] [11] [] t146008 = true := by
  decide +kernel
def t146007 : CertTree := (.conflictDup 2 4 8 11)
theorem t146007_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,4,0,11,3,2] [] [] t146007 = true := by
  decide +kernel
def t146006 : CertTree := (.branch false t178611 [(5,t178612),(8,t178613)])
theorem t146006_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,4,11,0,3,2] [] [] t146006 = true := by
  dsimp only [t146006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178611_ok,t178612_ok,t178613_ok]
  decide +kernel
def t146005 : CertTree := (.conflictDup 0 4 4 7)
theorem t146005_ok : checkTreeNode 12 85 12 [1,7,6,10,9,11,4,0,0,3,2] [] [] t146005 = true := by
  decide +kernel
def t146004 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146004_ok : checkTreeNode 12 85 12 [1,7,6,10,9,0,4,0,0,3,2] [11] [] t146004 = true := by
  decide +kernel
def t146003 : CertTree := (.conflictDup 0 3 8 10)
theorem t146003_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,4,0,11,3,2] [] [] t146003 = true := by
  decide +kernel
def t146002 : CertTree := (.conflictDup 2 4 6 8)
theorem t146002_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,4,11,0,3,2] [] [] t146002 = true := by
  decide +kernel
def t146001 : CertTree := (.conflictDup 2 4 5 7)
theorem t146001_ok : checkTreeNode 12 85 12 [1,7,6,9,10,11,4,0,0,3,2] [] [] t146001 = true := by
  decide +kernel
def t146000 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t146000_ok : checkTreeNode 12 85 12 [1,7,6,9,10,0,4,0,0,3,2] [11] [] t146000 = true := by
  decide +kernel
def t145764 : CertTree := (.branch false t178463 [(2,t178464),(4,t178465),(8,t178466)])
theorem t145764_ok : checkTreeNode 12 85 12 [1,9,0,8,0,4,7,6,0,3,2] [] [] t145764 = true := by
  dsimp only [t145764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178463_ok,t178464_ok,t178465_ok,t178466_ok]
  decide +kernel
def t145763 : CertTree := (.branch false t178459 [(2,t178460),(3,t178461),(8,t178462)])
theorem t145763_ok : checkTreeNode 12 85 12 [1,8,0,0,10,4,7,6,0,3,2] [] [] t145763 = true := by
  dsimp only [t145763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178459_ok,t178460_ok,t178461_ok,t178462_ok]
  decide +kernel
def t145762 : CertTree := (.branch false t178455 [(2,t178456),(4,t178457),(8,t178458)])
theorem t145762_ok : checkTreeNode 12 85 12 [1,8,0,10,0,4,7,6,0,3,2] [] [] t145762 = true := by
  dsimp only [t145762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178455_ok,t178456_ok,t178457_ok,t178458_ok]
  decide +kernel
def t145761 : CertTree := (.branch false t178451 [(3,t178452),(4,t178453),(8,t178454)])
theorem t145761_ok : checkTreeNode 12 85 12 [1,8,10,0,0,4,7,6,0,3,2] [] [] t145761 = true := by
  dsimp only [t145761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178451_ok,t178452_ok,t178453_ok,t178454_ok]
  decide +kernel
def t145760 : CertTree := (.branch false t178447 [(2,t178448),(6,t178449),(8,t178450)])
theorem t145760_ok : checkTreeNode 12 85 12 [1,9,0,8,7,4,0,6,0,3,2] [] [] t145760 = true := by
  dsimp only [t145760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178447_ok,t178448_ok,t178449_ok,t178450_ok]
  decide +kernel
def t145759 : CertTree := (.branch false t178443 [(3,t178444),(6,t178445),(8,t178446)])
theorem t145759_ok : checkTreeNode 12 85 12 [1,9,8,0,7,4,0,6,0,3,2] [] [] t145759 = true := by
  dsimp only [t145759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178443_ok,t178444_ok,t178445_ok,t178446_ok]
  decide +kernel
def t145758 : CertTree := (.branch false t178439 [(2,t178440),(3,t178441),(8,t178442)])
theorem t145758_ok : checkTreeNode 12 85 12 [1,8,0,0,7,4,10,6,0,3,2] [] [] t145758 = true := by
  dsimp only [t145758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178439_ok,t178440_ok,t178441_ok,t178442_ok]
  decide +kernel
def t145757 : CertTree := (.branch false t178435 [(2,t178436),(6,t178437),(8,t178438)])
theorem t145757_ok : checkTreeNode 12 85 12 [1,8,0,10,7,4,0,6,0,3,2] [] [] t145757 = true := by
  dsimp only [t145757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178435_ok,t178436_ok,t178437_ok,t178438_ok]
  decide +kernel
def t145756 : CertTree := (.branch false t178431 [(3,t178432),(6,t178433),(8,t178434)])
theorem t145756_ok : checkTreeNode 12 85 12 [1,8,10,0,7,4,0,6,0,3,2] [] [] t145756 = true := by
  dsimp only [t145756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178431_ok,t178432_ok,t178433_ok,t178434_ok]
  decide +kernel
def t145755 : CertTree := (.advance 5 7 t178430)
theorem t145755_ok : checkTreeNode 12 85 12 [1,10,9,7,0,4,8,6,0,3,2] [] [] t145755 = true := by
  dsimp only [t145755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178430_ok]
  decide +kernel
def t145754 : CertTree := (.conflictDup 6 8 8 10)
theorem t145754_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,8,6,11,3,2] [] [] t145754 = true := by
  decide +kernel
def t145753 : CertTree := (.conflictDup 3 5 5 8)
theorem t145753_ok : checkTreeNode 12 85 12 [1,9,0,7,11,4,8,6,0,3,2] [] [] t145753 = true := by
  decide +kernel
def t145752 : CertTree := (.conflictDup 2 4 5 8)
theorem t145752_ok : checkTreeNode 12 85 12 [1,9,11,7,0,4,8,6,0,3,2] [] [] t145752 = true := by
  decide +kernel
def t145751 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145751_ok : checkTreeNode 12 85 12 [1,9,0,7,0,4,8,6,0,3,2] [11] [] t145751 = true := by
  decide +kernel
def t145750 : CertTree := (.advance 4 6 t178429)
theorem t145750_ok : checkTreeNode 12 85 12 [1,9,0,7,8,4,0,6,11,3,2] [] [] t145750 = true := by
  dsimp only [t145750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178429_ok]
  decide +kernel
def t145749 : CertTree := (.conflictDup 3 5 5 7)
theorem t145749_ok : checkTreeNode 12 85 12 [1,9,0,7,8,4,11,6,0,3,2] [] [] t145749 = true := by
  decide +kernel
def t145748 : CertTree := (.advance 4 6 t178428)
theorem t145748_ok : checkTreeNode 12 85 12 [1,9,11,7,8,4,0,6,0,3,2] [] [] t145748 = true := by
  dsimp only [t145748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178428_ok]
  decide +kernel
def t145747 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145747_ok : checkTreeNode 12 85 12 [1,9,0,7,8,4,0,6,0,3,2] [11] [] t145747 = true := by
  decide +kernel
def t145746 : CertTree := (.conflictDup 1 3 7 9)
theorem t145746_ok : checkTreeNode 12 85 12 [1,9,8,7,0,4,0,6,11,3,2] [] [] t145746 = true := by
  decide +kernel
def t145745 : CertTree := (.conflictDup 1 3 6 8)
theorem t145745_ok : checkTreeNode 12 85 12 [1,9,8,7,0,4,11,6,0,3,2] [] [] t145745 = true := by
  decide +kernel
def t145744 : CertTree := (.conflictDup 2 4 4 6)
theorem t145744_ok : checkTreeNode 12 85 12 [1,9,8,7,11,4,0,6,0,3,2] [] [] t145744 = true := by
  decide +kernel
def t145743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145743_ok : checkTreeNode 12 85 12 [1,9,8,7,0,4,0,6,0,3,2] [11] [] t145743 = true := by
  decide +kernel
def t145742 : CertTree := (.conflictDup 6 8 8 11)
theorem t145742_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,10,6,11,3,2] [] [] t145742 = true := by
  decide +kernel
def t145741 : CertTree := (.branch false t178425 [(2,t178426),(8,t178427)])
theorem t145741_ok : checkTreeNode 12 85 12 [1,8,0,7,11,4,10,6,0,3,2] [] [] t145741 = true := by
  dsimp only [t145741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178425_ok,t178426_ok,t178427_ok]
  decide +kernel
def t145740 : CertTree := (.conflictDup 0 3 5 8)
theorem t145740_ok : checkTreeNode 12 85 12 [1,8,11,7,0,4,10,6,0,3,2] [] [] t145740 = true := by
  decide +kernel
def t145739 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145739_ok : checkTreeNode 12 85 12 [1,8,0,7,0,4,10,6,0,3,2] [11] [] t145739 = true := by
  decide +kernel
def t145738 : CertTree := (.conflictDup 4 6 8 10)
theorem t145738_ok : checkTreeNode 12 85 12 [1,8,0,7,10,4,0,6,11,3,2] [] [] t145738 = true := by
  decide +kernel
def t145737 : CertTree := (.conflictDup 3 5 6 8)
theorem t145737_ok : checkTreeNode 12 85 12 [1,8,0,7,10,4,11,6,0,3,2] [] [] t145737 = true := by
  decide +kernel
def t145736 : CertTree := (.branch false t178422 [(6,t178423),(8,t178424)])
theorem t145736_ok : checkTreeNode 12 85 12 [1,8,11,7,10,4,0,6,0,3,2] [] [] t145736 = true := by
  dsimp only [t145736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178422_ok,t178423_ok,t178424_ok]
  decide +kernel
def t145735 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t145735_ok : checkTreeNode 12 85 12 [1,8,0,7,10,4,0,6,0,3,2] [11] [] t145735 = true := by
  decide +kernel
def t145734 : CertTree := (.conflictDup 2 4 7 9)
theorem t145734_ok : checkTreeNode 12 85 12 [1,8,10,7,0,4,0,6,11,3,2] [] [] t145734 = true := by
  decide +kernel
def t145733 : CertTree := (.conflictDup 2 4 6 8)
theorem t145733_ok : checkTreeNode 12 85 12 [1,8,10,7,0,4,11,6,0,3,2] [] [] t145733 = true := by
  decide +kernel
def t145732 : CertTree := (.conflictDup 1 3 3 5)
theorem t145732_ok : checkTreeNode 12 85 12 [1,8,10,7,11,4,0,6,0,3,2] [] [] t145732 = true := by
  decide +kernel
def t145731 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145731_ok : checkTreeNode 12 85 12 [1,8,10,7,0,4,0,6,0,3,2] [11] [] t145731 = true := by
  decide +kernel
def t106366 : CertTree := (.conflictDup 2 4 8 10)
theorem t106366_ok : checkTreeNode 12 85 11 [1,0,6,7,9,0,4,8,10,3,2] [] [] t106366 = true := by
  decide +kernel
def t106365 : CertTree := (.conflictDup 2 5 5 8)
theorem t106365_ok : checkTreeNode 12 85 11 [1,0,6,7,9,10,4,8,0,3,2] [] [] t106365 = true := by
  decide +kernel
def t106364 : CertTree := (.conflictDup 1 3 3 5)
theorem t106364_ok : checkTreeNode 12 85 11 [1,10,6,7,9,0,4,8,0,3,2] [] [] t106364 = true := by
  decide +kernel
def t106363 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106363_ok : checkTreeNode 12 85 11 [1,0,6,7,9,0,4,8,0,3,2] [10] [] t106363 = true := by
  decide +kernel
def t106362 : CertTree := (.branch false t146012 [(4,t146013),(5,t146014),(8,t146015)])
theorem t106362_ok : checkTreeNode 12 85 11 [1,9,6,7,0,0,4,8,0,3,2] [] [] t106362 = true := by
  dsimp only [t106362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146012_ok,t146013_ok,t146014_ok,t146015_ok]
  decide +kernel
def t106361 : CertTree := (.conflictDup 2 4 8 10)
theorem t106361_ok : checkTreeNode 12 85 11 [1,0,6,7,9,8,4,0,10,3,2] [] [] t106361 = true := by
  decide +kernel
def t106360 : CertTree := (.conflictDup 2 5 5 8)
theorem t106360_ok : checkTreeNode 12 85 11 [1,0,6,7,9,8,4,10,0,3,2] [] [] t106360 = true := by
  decide +kernel
def t106359 : CertTree := (.conflictDup 0 3 4 6)
theorem t106359_ok : checkTreeNode 12 85 11 [1,10,6,7,9,8,4,0,0,3,2] [] [] t106359 = true := by
  decide +kernel
def t106358 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t106358_ok : checkTreeNode 12 85 11 [1,0,6,7,9,8,4,0,0,3,2] [10] [] t106358 = true := by
  decide +kernel
def t106357 : CertTree := (.branch false t146008 [(4,t146009),(7,t146010),(8,t146011)])
theorem t106357_ok : checkTreeNode 12 85 11 [1,9,6,7,0,8,4,0,0,3,2] [] [] t106357 = true := by
  dsimp only [t106357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146008_ok,t146009_ok,t146010_ok,t146011_ok]
  decide +kernel
def t106356 : CertTree := (.conflictDup 6 8 8 11)
theorem t106356_ok : checkTreeNode 12 85 11 [1,0,6,7,8,0,4,10,9,3,2] [] [] t106356 = true := by
  decide +kernel
def t106355 : CertTree := (.conflictDup 5 7 8 11)
theorem t106355_ok : checkTreeNode 12 85 11 [1,0,6,7,8,10,4,0,9,3,2] [] [] t106355 = true := by
  decide +kernel
def t106354 : CertTree := (.dual 4 [(1,p 0x4c841c398c),(1,p 0x8420398c)] [])
theorem t106354_ok : checkTreeNode 12 85 11 [1,10,6,7,8,0,4,0,9,3,2] [] [] t106354 = true := by
  decide +kernel
def t106353 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t106353_ok : checkTreeNode 12 85 11 [1,0,6,7,8,0,4,0,9,3,2] [10] [] t106353 = true := by
  decide +kernel
def t106352 : CertTree := (.conflictDup 0 3 8 11)
theorem t106352_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,4,0,10,3,2] [] [] t106352 = true := by
  decide +kernel
def t106351 : CertTree := (.conflictDup 1 3 6 8)
theorem t106351_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,4,10,0,3,2] [] [] t106351 = true := by
  decide +kernel
def t106350 : CertTree := (.conflictDup 1 3 5 7)
theorem t106350_ok : checkTreeNode 12 85 11 [1,8,6,7,0,10,4,0,0,3,2] [] [] t106350 = true := by
  decide +kernel
def t106349 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t106349_ok : checkTreeNode 12 85 11 [1,8,6,7,10,0,4,0,0,3,2] [] [] t106349 = true := by
  decide +kernel
def t106348 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t106348_ok : checkTreeNode 12 85 11 [1,8,6,7,0,0,4,0,0,3,2] [10] [] t106348 = true := by
  decide +kernel
def t106347 : CertTree := (.conflictDup 1 3 8 10)
theorem t106347_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,4,0,10,3,2] [] [] t106347 = true := by
  decide +kernel
def t106346 : CertTree := (.conflictDup 0 3 6 8)
theorem t106346_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,4,10,0,3,2] [] [] t106346 = true := by
  decide +kernel
def t106345 : CertTree := (.conflictDup 0 3 5 7)
theorem t106345_ok : checkTreeNode 12 85 11 [1,7,6,0,9,10,4,0,0,3,2] [] [] t106345 = true := by
  decide +kernel
def t106344 : CertTree := (.branch false t146004 [(5,t146005),(7,t146006),(8,t146007)])
theorem t106344_ok : checkTreeNode 12 85 11 [1,7,6,10,9,0,4,0,0,3,2] [] [] t106344 = true := by
  dsimp only [t106344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146004_ok,t146005_ok,t146006_ok,t146007_ok]
  decide +kernel
def t106343 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t106343_ok : checkTreeNode 12 85 11 [1,7,6,0,9,0,4,0,0,3,2] [10] [] t106343 = true := by
  decide +kernel
def t106342 : CertTree := (.conflictDup 2 4 8 11)
theorem t106342_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,4,0,10,3,2] [] [] t106342 = true := by
  decide +kernel
def t106341 : CertTree := (.conflictDup 0 3 6 8)
theorem t106341_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,4,10,0,3,2] [] [] t106341 = true := by
  decide +kernel
def t106340 : CertTree := (.conflictDup 0 3 5 7)
theorem t106340_ok : checkTreeNode 12 85 11 [1,7,6,9,0,10,4,0,0,3,2] [] [] t106340 = true := by
  decide +kernel
def t106339 : CertTree := (.branch false t146000 [(5,t146001),(7,t146002),(8,t146003)])
theorem t106339_ok : checkTreeNode 12 85 11 [1,7,6,9,10,0,4,0,0,3,2] [] [] t106339 = true := by
  dsimp only [t106339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146000_ok,t146001_ok,t146002_ok,t146003_ok]
  decide +kernel
def t106338 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t106338_ok : checkTreeNode 12 85 11 [1,7,6,9,0,0,4,0,0,3,2] [10] [] t106338 = true := by
  decide +kernel
def t106197 : CertTree := (.advance 5 7 t145764)
theorem t106197_ok : checkTreeNode 12 85 11 [1,9,0,8,0,4,7,6,0,3,2] [] [] t106197 = true := by
  dsimp only [t106197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145764_ok]
  decide +kernel
def t106196 : CertTree := (.conflictDup 6 8 8 10)
theorem t106196_ok : checkTreeNode 12 85 11 [1,8,0,0,0,4,7,6,10,3,2] [] [] t106196 = true := by
  decide +kernel
def t106195 : CertTree := (.advance 5 7 t145763)
theorem t106195_ok : checkTreeNode 12 85 11 [1,8,0,0,10,4,7,6,0,3,2] [] [] t106195 = true := by
  dsimp only [t106195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145763_ok]
  decide +kernel
def t106194 : CertTree := (.advance 5 7 t145762)
theorem t106194_ok : checkTreeNode 12 85 11 [1,8,0,10,0,4,7,6,0,3,2] [] [] t106194 = true := by
  dsimp only [t106194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145762_ok]
  decide +kernel
def t106193 : CertTree := (.advance 5 7 t145761)
theorem t106193_ok : checkTreeNode 12 85 11 [1,8,10,0,0,4,7,6,0,3,2] [] [] t106193 = true := by
  dsimp only [t106193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145761_ok]
  decide +kernel
def t106192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t106192_ok : checkTreeNode 12 85 11 [1,8,0,0,0,4,7,6,0,3,2] [10] [] t106192 = true := by
  decide +kernel
def t106191 : CertTree := (.conflictDup 4 7 7 10)
theorem t106191_ok : checkTreeNode 12 85 11 [1,0,9,0,7,4,8,6,10,3,2] [] [] t106191 = true := by
  decide +kernel
def t106190 : CertTree := (.conflictDup 2 4 4 7)
theorem t106190_ok : checkTreeNode 12 85 11 [1,0,9,10,7,4,8,6,0,3,2] [] [] t106190 = true := by
  decide +kernel
def t106189 : CertTree := (.conflictDup 1 3 4 7)
theorem t106189_ok : checkTreeNode 12 85 11 [1,10,9,0,7,4,8,6,0,3,2] [] [] t106189 = true := by
  decide +kernel
def t106188 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106188_ok : checkTreeNode 12 85 11 [1,0,9,0,7,4,8,6,0,3,2] [10] [] t106188 = true := by
  decide +kernel
def t106187 : CertTree := (.advance 4 6 t145760)
theorem t106187_ok : checkTreeNode 12 85 11 [1,9,0,8,7,4,0,6,0,3,2] [] [] t106187 = true := by
  dsimp only [t106187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145760_ok]
  decide +kernel
def t106186 : CertTree := (.conflictDup 6 8 8 11)
theorem t106186_ok : checkTreeNode 12 85 11 [1,0,8,0,7,4,9,6,10,3,2] [] [] t106186 = true := by
  decide +kernel
def t106185 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t106185_ok : checkTreeNode 12 85 11 [1,0,8,10,7,4,9,6,0,3,2] [] [] t106185 = true := by
  decide +kernel
def t106184 : CertTree := (.conflictDup 0 3 5 8)
theorem t106184_ok : checkTreeNode 12 85 11 [1,10,8,0,7,4,9,6,0,3,2] [] [] t106184 = true := by
  decide +kernel
def t106183 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106183_ok : checkTreeNode 12 85 11 [1,0,8,0,7,4,9,6,0,3,2] [10] [] t106183 = true := by
  decide +kernel
def t106182 : CertTree := (.advance 4 6 t145759)
theorem t106182_ok : checkTreeNode 12 85 11 [1,9,8,0,7,4,0,6,0,3,2] [] [] t106182 = true := by
  dsimp only [t106182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145759_ok]
  decide +kernel
def t106181 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24318818c2),(1,p 0x1218c6)] [])
theorem t106181_ok : checkTreeNode 12 85 11 [1,8,0,0,7,4,0,6,10,3,2] [] [] t106181 = true := by
  decide +kernel
def t106180 : CertTree := (.advance 4 6 t145758)
theorem t106180_ok : checkTreeNode 12 85 11 [1,8,0,0,7,4,10,6,0,3,2] [] [] t106180 = true := by
  dsimp only [t106180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145758_ok]
  decide +kernel
def t106179 : CertTree := (.advance 4 6 t145757)
theorem t106179_ok : checkTreeNode 12 85 11 [1,8,0,10,7,4,0,6,0,3,2] [] [] t106179 = true := by
  dsimp only [t106179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145757_ok]
  decide +kernel
def t106178 : CertTree := (.advance 4 6 t145756)
theorem t106178_ok : checkTreeNode 12 85 11 [1,8,10,0,7,4,0,6,0,3,2] [] [] t106178 = true := by
  dsimp only [t106178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145756_ok]
  decide +kernel
def t106177 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t106177_ok : checkTreeNode 12 85 11 [1,8,0,0,7,4,0,6,0,3,2] [10] [] t106177 = true := by
  decide +kernel
def t106176 : CertTree := (.conflictDup 2 4 7 9)
theorem t106176_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,8,6,10,3,2] [] [] t106176 = true := by
  decide +kernel
def t106175 : CertTree := (.conflictDup 4 6 6 8)
theorem t106175_ok : checkTreeNode 12 85 11 [1,0,9,7,10,4,8,6,0,3,2] [] [] t106175 = true := by
  decide +kernel
def t106174 : CertTree := (.advance 0 2 t145755)
theorem t106174_ok : checkTreeNode 12 85 11 [1,10,9,7,0,4,8,6,0,3,2] [] [] t106174 = true := by
  dsimp only [t106174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145755_ok]
  decide +kernel
def t106173 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106173_ok : checkTreeNode 12 85 11 [1,0,9,7,0,4,8,6,0,3,2] [10] [] t106173 = true := by
  decide +kernel
def t106172 : CertTree := (.branch false t145751 [(2,t145752),(4,t145753),(8,t145754)])
theorem t106172_ok : checkTreeNode 12 85 11 [1,9,0,7,0,4,8,6,0,3,2] [] [] t106172 = true := by
  dsimp only [t106172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145751_ok,t145752_ok,t145753_ok,t145754_ok]
  decide +kernel
def t106171 : CertTree := (.branch false t145747 [(2,t145748),(6,t145749),(8,t145750)])
theorem t106171_ok : checkTreeNode 12 85 11 [1,9,0,7,8,4,0,6,0,3,2] [] [] t106171 = true := by
  dsimp only [t106171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145747_ok,t145748_ok,t145749_ok,t145750_ok]
  decide +kernel
def t106170 : CertTree := (.branch false t145743 [(4,t145744),(6,t145745),(8,t145746)])
theorem t106170_ok : checkTreeNode 12 85 11 [1,9,8,7,0,4,0,6,0,3,2] [] [] t106170 = true := by
  dsimp only [t106170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145743_ok,t145744_ok,t145745_ok,t145746_ok]
  decide +kernel
def t106169 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t106169_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,0,6,10,3,2] [] [] t106169 = true := by
  decide +kernel
def t106168 : CertTree := (.branch false t145739 [(2,t145740),(4,t145741),(8,t145742)])
theorem t106168_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,10,6,0,3,2] [] [] t106168 = true := by
  dsimp only [t106168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145739_ok,t145740_ok,t145741_ok,t145742_ok]
  decide +kernel
def t106167 : CertTree := (.branch false t145735 [(2,t145736),(6,t145737),(8,t145738)])
theorem t106167_ok : checkTreeNode 12 85 11 [1,8,0,7,10,4,0,6,0,3,2] [] [] t106167 = true := by
  dsimp only [t106167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145735_ok,t145736_ok,t145737_ok,t145738_ok]
  decide +kernel
def t106166 : CertTree := (.branch false t145731 [(4,t145732),(6,t145733),(8,t145734)])
theorem t106166_ok : checkTreeNode 12 85 11 [1,8,10,7,0,4,0,6,0,3,2] [] [] t106166 = true := by
  dsimp only [t106166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145731_ok,t145732_ok,t145733_ok,t145734_ok]
  decide +kernel
def t106165 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106165_ok : checkTreeNode 12 85 11 [1,8,0,7,0,4,0,6,0,3,2] [10] [] t106165 = true := by
  decide +kernel
def t68381 : CertTree := (.conflictDup 6 8 8 10)
theorem t68381_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,4,8,9,3,2] [] [] t68381 = true := by
  decide +kernel
def t68380 : CertTree := (.conflictDup 2 4 5 7)
theorem t68380_ok : checkTreeNode 12 85 10 [1,0,6,7,0,9,4,8,0,3,2] [] [] t68380 = true := by
  decide +kernel
def t68379 : CertTree := (.branch false t106363 [(1,t106364),(5,t106365),(8,t106366)])
theorem t68379_ok : checkTreeNode 12 85 10 [1,0,6,7,9,0,4,8,0,3,2] [] [] t68379 = true := by
  dsimp only [t68379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106363_ok,t106364_ok,t106365_ok,t106366_ok]
  decide +kernel
def t68378 : CertTree := (.advance 0 2 t106362)
theorem t68378_ok : checkTreeNode 12 85 10 [1,9,6,7,0,0,4,8,0,3,2] [] [] t68378 = true := by
  dsimp only [t68378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106362_ok]
  decide +kernel
def t68377 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68377_ok : checkTreeNode 12 85 10 [1,0,6,7,0,0,4,8,0,3,2] [9] [] t68377 = true := by
  decide +kernel
def t68376 : CertTree := (.conflictDup 5 7 8 10)
theorem t68376_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,4,0,9,3,2] [] [] t68376 = true := by
  decide +kernel
def t68375 : CertTree := (.conflictDup 2 4 6 8)
theorem t68375_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,4,9,0,3,2] [] [] t68375 = true := by
  decide +kernel
def t68374 : CertTree := (.branch false t106358 [(1,t106359),(7,t106360),(8,t106361)])
theorem t68374_ok : checkTreeNode 12 85 10 [1,0,6,7,9,8,4,0,0,3,2] [] [] t68374 = true := by
  dsimp only [t68374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106358_ok,t106359_ok,t106360_ok,t106361_ok]
  decide +kernel
def t68373 : CertTree := (.advance 0 2 t106357)
theorem t68373_ok : checkTreeNode 12 85 10 [1,9,6,7,0,8,4,0,0,3,2] [] [] t68373 = true := by
  dsimp only [t68373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106357_ok]
  decide +kernel
def t68372 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68372_ok : checkTreeNode 12 85 10 [1,0,6,7,0,8,4,0,0,3,2] [9] [] t68372 = true := by
  decide +kernel
def t68371 : CertTree := (.branch false t106353 [(1,t106354),(5,t106355),(7,t106356)])
theorem t68371_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,4,0,9,3,2] [] [] t68371 = true := by
  dsimp only [t68371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106353_ok,t106354_ok,t106355_ok,t106356_ok]
  decide +kernel
def t68370 : CertTree := (.conflictDup 2 4 6 8)
theorem t68370_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,4,9,0,3,2] [] [] t68370 = true := by
  decide +kernel
def t68369 : CertTree := (.conflictDup 2 4 5 7)
theorem t68369_ok : checkTreeNode 12 85 10 [1,0,6,7,8,9,4,0,0,3,2] [] [] t68369 = true := by
  decide +kernel
def t68368 : CertTree := (.conflictDup 1 3 3 5)
theorem t68368_ok : checkTreeNode 12 85 10 [1,9,6,7,8,0,4,0,0,3,2] [] [] t68368 = true := by
  decide +kernel
def t68367 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t68367_ok : checkTreeNode 12 85 10 [1,0,6,7,8,0,4,0,0,3,2] [9] [] t68367 = true := by
  decide +kernel
def t68366 : CertTree := (.branch false t106348 [(4,t106349),(5,t106350),(7,t106351),(8,t106352)])
theorem t68366_ok : checkTreeNode 12 85 10 [1,8,6,7,0,0,4,0,0,3,2] [] [] t68366 = true := by
  dsimp only [t68366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106348_ok,t106349_ok,t106350_ok,t106351_ok,t106352_ok]
  decide +kernel
def t68365 : CertTree := (.conflictDup 0 3 8 11)
theorem t68365_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,4,0,9,3,2] [] [] t68365 = true := by
  decide +kernel
def t68364 : CertTree := (.conflictDup 1 3 6 8)
theorem t68364_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,4,9,0,3,2] [] [] t68364 = true := by
  decide +kernel
def t68363 : CertTree := (.conflictDup 1 3 5 7)
theorem t68363_ok : checkTreeNode 12 85 10 [1,7,6,0,0,9,4,0,0,3,2] [] [] t68363 = true := by
  decide +kernel
def t68362 : CertTree := (.branch false t106343 [(3,t106344),(5,t106345),(7,t106346),(8,t106347)])
theorem t68362_ok : checkTreeNode 12 85 10 [1,7,6,0,9,0,4,0,0,3,2] [] [] t68362 = true := by
  dsimp only [t68362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106343_ok,t106344_ok,t106345_ok,t106346_ok,t106347_ok]
  decide +kernel
def t68361 : CertTree := (.branch false t106338 [(4,t106339),(5,t106340),(7,t106341),(8,t106342)])
theorem t68361_ok : checkTreeNode 12 85 10 [1,7,6,9,0,0,4,0,0,3,2] [] [] t68361 = true := by
  dsimp only [t68361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106338_ok,t106339_ok,t106340_ok,t106341_ok,t106342_ok]
  decide +kernel
def t68360 : CertTree := (.dual 48 [(2,p 0x175cb41c9a278c41852082902),(1,p 0x175c941c89e68a41842082102),(2,p 0x175c841c89e68841842082102),(3,p 0x1744841c79a2908),(1,p 0x84206962108)] [])
theorem t68360_ok : checkTreeNode 12 85 10 [1,7,6,0,0,0,4,0,0,3,2] [9] [] t68360 = true := by
  decide +kernel
def t68319 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t68319_ok : checkTreeNode 12 85 10 [1,0,0,8,0,4,7,6,9,3,2] [] [] t68319 = true := by
  decide +kernel
def t68318 : CertTree := (.conflictDup 4 6 6 8)
theorem t68318_ok : checkTreeNode 12 85 10 [1,0,0,8,9,4,7,6,0,3,2] [] [] t68318 = true := by
  decide +kernel
def t68317 : CertTree := (.conflictDup 2 4 5 8)
theorem t68317_ok : checkTreeNode 12 85 10 [1,0,9,8,0,4,7,6,0,3,2] [] [] t68317 = true := by
  decide +kernel
def t68316 : CertTree := (.advance 0 2 t106197)
theorem t68316_ok : checkTreeNode 12 85 10 [1,9,0,8,0,4,7,6,0,3,2] [] [] t68316 = true := by
  dsimp only [t68316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106197_ok]
  decide +kernel
def t68315 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68315_ok : checkTreeNode 12 85 10 [1,0,0,8,0,4,7,6,0,3,2] [9] [] t68315 = true := by
  decide +kernel
def t68314 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t68314_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,7,6,9,3,2] [] [] t68314 = true := by
  decide +kernel
def t68313 : CertTree := (.conflictDup 4 6 6 8)
theorem t68313_ok : checkTreeNode 12 85 10 [1,0,8,0,9,4,7,6,0,3,2] [] [] t68313 = true := by
  decide +kernel
def t68312 : CertTree := (.conflictDup 2 4 5 8)
theorem t68312_ok : checkTreeNode 12 85 10 [1,0,8,9,0,4,7,6,0,3,2] [] [] t68312 = true := by
  decide +kernel
def t68311 : CertTree := (.conflictDup 1 3 5 8)
theorem t68311_ok : checkTreeNode 12 85 10 [1,9,8,0,0,4,7,6,0,3,2] [] [] t68311 = true := by
  decide +kernel
def t68310 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68310_ok : checkTreeNode 12 85 10 [1,0,8,0,0,4,7,6,0,3,2] [9] [] t68310 = true := by
  decide +kernel
def t68309 : CertTree := (.branch false t106192 [(2,t106193),(3,t106194),(4,t106195),(8,t106196)])
theorem t68309_ok : checkTreeNode 12 85 10 [1,8,0,0,0,4,7,6,0,3,2] [] [] t68309 = true := by
  dsimp only [t68309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106192_ok,t106193_ok,t106194_ok,t106195_ok,t106196_ok]
  decide +kernel
def t68308 : CertTree := (.conflictDup 6 8 8 11)
theorem t68308_ok : checkTreeNode 12 85 10 [1,0,0,0,7,4,8,6,9,3,2] [] [] t68308 = true := by
  decide +kernel
def t68307 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68307_ok : checkTreeNode 12 85 10 [1,0,0,9,7,4,8,6,0,3,2] [] [] t68307 = true := by
  decide +kernel
def t68306 : CertTree := (.branch false t106188 [(1,t106189),(3,t106190),(8,t106191)])
theorem t68306_ok : checkTreeNode 12 85 10 [1,0,9,0,7,4,8,6,0,3,2] [] [] t68306 = true := by
  dsimp only [t68306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106188_ok,t106189_ok,t106190_ok,t106191_ok]
  decide +kernel
def t68305 : CertTree := (.dual 10002 [(1667,p 0xb96940d24318818c2),(3333,p 0x1218c6)] [])
theorem t68305_ok : checkTreeNode 12 85 10 [1,9,0,0,7,4,8,6,0,3,2] [] [] t68305 = true := by
  decide +kernel
def t68304 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t68304_ok : checkTreeNode 12 85 10 [1,0,0,0,7,4,8,6,0,3,2] [9] [] t68304 = true := by
  decide +kernel
def t68303 : CertTree := (.conflictDup 3 5 7 9)
theorem t68303_ok : checkTreeNode 12 85 10 [1,0,0,8,7,4,0,6,9,3,2] [] [] t68303 = true := by
  decide +kernel
def t68302 : CertTree := (.conflictDup 3 5 6 8)
theorem t68302_ok : checkTreeNode 12 85 10 [1,0,0,8,7,4,9,6,0,3,2] [] [] t68302 = true := by
  decide +kernel
def t68301 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68301_ok : checkTreeNode 12 85 10 [1,0,9,8,7,4,0,6,0,3,2] [] [] t68301 = true := by
  decide +kernel
def t68300 : CertTree := (.advance 0 2 t106187)
theorem t68300_ok : checkTreeNode 12 85 10 [1,9,0,8,7,4,0,6,0,3,2] [] [] t68300 = true := by
  dsimp only [t68300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106187_ok]
  decide +kernel
def t68299 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68299_ok : checkTreeNode 12 85 10 [1,0,0,8,7,4,0,6,0,3,2] [9] [] t68299 = true := by
  decide +kernel
def t68298 : CertTree := (.dual 10 [(2,p 0x1120e60e728d14830e1882),(1,p 0xa1082)] [])
theorem t68298_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,0,6,9,3,2] [] [] t68298 = true := by
  decide +kernel
def t68297 : CertTree := (.branch false t106183 [(1,t106184),(3,t106185),(8,t106186)])
theorem t68297_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,9,6,0,3,2] [] [] t68297 = true := by
  dsimp only [t68297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106183_ok,t106184_ok,t106185_ok,t106186_ok]
  decide +kernel
def t68296 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t68296_ok : checkTreeNode 12 85 10 [1,0,8,9,7,4,0,6,0,3,2] [] [] t68296 = true := by
  decide +kernel
def t68295 : CertTree := (.advance 0 2 t106182)
theorem t68295_ok : checkTreeNode 12 85 10 [1,9,8,0,7,4,0,6,0,3,2] [] [] t68295 = true := by
  dsimp only [t68295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106182_ok]
  decide +kernel
def t68294 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68294_ok : checkTreeNode 12 85 10 [1,0,8,0,7,4,0,6,0,3,2] [9] [] t68294 = true := by
  decide +kernel
def t68293 : CertTree := (.branch false t106177 [(2,t106178),(3,t106179),(6,t106180),(8,t106181)])
theorem t68293_ok : checkTreeNode 12 85 10 [1,8,0,0,7,4,0,6,0,3,2] [] [] t68293 = true := by
  dsimp only [t68293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106177_ok,t106178_ok,t106179_ok,t106180_ok,t106181_ok]
  decide +kernel
def t68292 : CertTree := (.conflictDup 6 8 8 11)
theorem t68292_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,8,6,9,3,2] [] [] t68292 = true := by
  decide +kernel
def t68291 : CertTree := (.dual 13 [(1,p 0x2e5a502d2716930949479a3082)] [])
theorem t68291_ok : checkTreeNode 12 85 10 [1,0,0,7,9,4,8,6,0,3,2] [] [] t68291 = true := by
  decide +kernel
def t68290 : CertTree := (.branch false t106173 [(1,t106174),(4,t106175),(8,t106176)])
theorem t68290_ok : checkTreeNode 12 85 10 [1,0,9,7,0,4,8,6,0,3,2] [] [] t68290 = true := by
  dsimp only [t68290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106173_ok,t106174_ok,t106175_ok,t106176_ok]
  decide +kernel
def t68289 : CertTree := (.advance 0 2 t106172)
theorem t68289_ok : checkTreeNode 12 85 10 [1,9,0,7,0,4,8,6,0,3,2] [] [] t68289 = true := by
  dsimp only [t68289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106172_ok]
  decide +kernel
def t68288 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t68288_ok : checkTreeNode 12 85 10 [1,0,0,7,0,4,8,6,0,3,2] [9] [] t68288 = true := by
  decide +kernel
def t68287 : CertTree := (.conflictDup 4 6 8 10)
theorem t68287_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,0,6,9,3,2] [] [] t68287 = true := by
  decide +kernel
def t68286 : CertTree := (.conflictDup 3 5 6 8)
theorem t68286_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,9,6,0,3,2] [] [] t68286 = true := by
  decide +kernel
def t68285 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68285_ok : checkTreeNode 12 85 10 [1,0,9,7,8,4,0,6,0,3,2] [] [] t68285 = true := by
  decide +kernel
def t68284 : CertTree := (.advance 0 2 t106171)
theorem t68284_ok : checkTreeNode 12 85 10 [1,9,0,7,8,4,0,6,0,3,2] [] [] t68284 = true := by
  dsimp only [t68284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106171_ok]
  decide +kernel
def t68283 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t68283_ok : checkTreeNode 12 85 10 [1,0,0,7,8,4,0,6,0,3,2] [9] [] t68283 = true := by
  decide +kernel
def t68282 : CertTree := (.conflictDup 2 4 7 9)
theorem t68282_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,0,6,9,3,2] [] [] t68282 = true := by
  decide +kernel
def t68281 : CertTree := (.conflictDup 2 4 6 8)
theorem t68281_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,9,6,0,3,2] [] [] t68281 = true := by
  decide +kernel
def t68280 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68280_ok : checkTreeNode 12 85 10 [1,0,8,7,9,4,0,6,0,3,2] [] [] t68280 = true := by
  decide +kernel
def t68279 : CertTree := (.advance 0 2 t106170)
theorem t68279_ok : checkTreeNode 12 85 10 [1,9,8,7,0,4,0,6,0,3,2] [] [] t68279 = true := by
  dsimp only [t68279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106170_ok]
  decide +kernel
def t68278 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68278_ok : checkTreeNode 12 85 10 [1,0,8,7,0,4,0,6,0,3,2] [9] [] t68278 = true := by
  decide +kernel
def t68277 : CertTree := (.branch false t106165 [(2,t106166),(4,t106167),(6,t106168),(8,t106169)])
theorem t68277_ok : checkTreeNode 12 85 10 [1,8,0,7,0,4,0,6,0,3,2] [] [] t68277 = true := by
  dsimp only [t68277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106165_ok,t106166_ok,t106167_ok,t106168_ok,t106169_ok]
  decide +kernel
def t36701 : CertTree := (.conflictDup 2 4 8 11)
theorem t36701_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,4,0,8,3,2] [] [] t36701 = true := by
  decide +kernel
def t36700 : CertTree := (.branch false t68377 [(1,t68378),(4,t68379),(5,t68380),(8,t68381)])
theorem t36700_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,4,8,0,3,2] [] [] t36700 = true := by
  dsimp only [t36700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68377_ok,t68378_ok,t68379_ok,t68380_ok,t68381_ok]
  decide +kernel
def t36699 : CertTree := (.branch false t68372 [(1,t68373),(4,t68374),(7,t68375),(8,t68376)])
theorem t36699_ok : checkTreeNode 12 85 9 [1,0,6,7,0,8,4,0,0,3,2] [] [] t36699 = true := by
  dsimp only [t36699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68372_ok,t68373_ok,t68374_ok,t68375_ok,t68376_ok]
  decide +kernel
def t36698 : CertTree := (.branch false t68367 [(1,t68368),(5,t68369),(7,t68370),(8,t68371)])
theorem t36698_ok : checkTreeNode 12 85 9 [1,0,6,7,8,0,4,0,0,3,2] [] [] t36698 = true := by
  dsimp only [t36698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68367_ok,t68368_ok,t68369_ok,t68370_ok,t68371_ok]
  decide +kernel
def t36697 : CertTree := (.advance 0 2 t68366)
theorem t36697_ok : checkTreeNode 12 85 9 [1,8,6,7,0,0,4,0,0,3,2] [] [] t36697 = true := by
  dsimp only [t36697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68366_ok]
  decide +kernel
def t36696 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t36696_ok : checkTreeNode 12 85 9 [1,0,6,7,0,0,4,0,0,3,2] [8] [] t36696 = true := by
  decide +kernel
def t36695 : CertTree := (.branch false t68360 [(3,t68361),(4,t68362),(5,t68363),(7,t68364),(8,t68365)])
theorem t36695_ok : checkTreeNode 12 85 9 [1,7,6,0,0,0,4,0,0,3,2] [] [] t36695 = true := by
  dsimp only [t36695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68360_ok,t68361_ok,t68362_ok,t68363_ok,t68364_ok,t68365_ok]
  decide +kernel
def t36675 : CertTree := (.conflictDup 6 8 8 11)
theorem t36675_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,7,6,8,3,2] [] [] t36675 = true := by
  decide +kernel
def t36674 : CertTree := (.dual 10004 [(556,p 0xb96940b49c5a4c2d252279a3082),(277,p 0x172d281a48e1882),(556,p 0x1238a1082),(1111,p 0x38a1082)] [])
theorem t36674_ok : checkTreeNode 12 85 9 [1,0,0,0,8,4,7,6,0,3,2] [] [] t36674 = true := by
  decide +kernel
def t36673 : CertTree := (.branch false t68315 [(1,t68316),(2,t68317),(4,t68318),(8,t68319)])
theorem t36673_ok : checkTreeNode 12 85 9 [1,0,0,8,0,4,7,6,0,3,2] [] [] t36673 = true := by
  dsimp only [t36673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68315_ok,t68316_ok,t68317_ok,t68318_ok,t68319_ok]
  decide +kernel
def t36672 : CertTree := (.branch false t68310 [(1,t68311),(3,t68312),(4,t68313),(8,t68314)])
theorem t36672_ok : checkTreeNode 12 85 9 [1,0,8,0,0,4,7,6,0,3,2] [] [] t36672 = true := by
  dsimp only [t36672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68310_ok,t68311_ok,t68312_ok,t68313_ok,t68314_ok]
  decide +kernel
def t36671 : CertTree := (.advance 0 2 t68309)
theorem t36671_ok : checkTreeNode 12 85 9 [1,8,0,0,0,4,7,6,0,3,2] [] [] t36671 = true := by
  dsimp only [t36671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68309_ok]
  decide +kernel
def t36670 : CertTree := (.dual 48 [(2,p 0x172d2816938949889e6962882),(1,p 0xb96940949c79a5922082),(2,p 0x5cb4a079a4922082),(3,p 0xb4a469638e1882),(1,p 0xb10840a1082)] [])
theorem t36670_ok : checkTreeNode 12 85 9 [1,0,0,0,0,4,7,6,0,3,2] [8] [] t36670 = true := by
  decide +kernel
def t36669 : CertTree := (.conflictDup 4 6 8 10)
theorem t36669_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,0,6,8,3,2] [] [] t36669 = true := by
  decide +kernel
def t36668 : CertTree := (.branch false t68304 [(1,t68305),(2,t68306),(3,t68307),(8,t68308)])
theorem t36668_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,8,6,0,3,2] [] [] t36668 = true := by
  dsimp only [t36668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68304_ok,t68305_ok,t68306_ok,t68307_ok,t68308_ok]
  decide +kernel
def t36667 : CertTree := (.branch false t68299 [(1,t68300),(2,t68301),(6,t68302),(8,t68303)])
theorem t36667_ok : checkTreeNode 12 85 9 [1,0,0,8,7,4,0,6,0,3,2] [] [] t36667 = true := by
  dsimp only [t36667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68299_ok,t68300_ok,t68301_ok,t68302_ok,t68303_ok]
  decide +kernel
def t36666 : CertTree := (.branch false t68294 [(1,t68295),(3,t68296),(6,t68297),(8,t68298)])
theorem t36666_ok : checkTreeNode 12 85 9 [1,0,8,0,7,4,0,6,0,3,2] [] [] t36666 = true := by
  dsimp only [t36666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68294_ok,t68295_ok,t68296_ok,t68297_ok,t68298_ok]
  decide +kernel
def t36665 : CertTree := (.advance 0 2 t68293)
theorem t36665_ok : checkTreeNode 12 85 9 [1,8,0,0,7,4,0,6,0,3,2] [] [] t36665 = true := by
  dsimp only [t36665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68293_ok]
  decide +kernel
def t36664 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t36664_ok : checkTreeNode 12 85 9 [1,0,0,0,7,4,0,6,0,3,2] [8] [] t36664 = true := by
  decide +kernel
def t36663 : CertTree := (.dual 8 [(1,p 0x2641cc34629048e1882),(1,p 0x2239cc34629048e1882)] [])
theorem t36663_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,6,8,3,2] [] [] t36663 = true := by
  decide +kernel
def t36662 : CertTree := (.branch false t68288 [(1,t68289),(2,t68290),(4,t68291),(8,t68292)])
theorem t36662_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,8,6,0,3,2] [] [] t36662 = true := by
  dsimp only [t36662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68288_ok,t68289_ok,t68290_ok,t68291_ok,t68292_ok]
  decide +kernel
def t36661 : CertTree := (.branch false t68283 [(1,t68284),(2,t68285),(6,t68286),(8,t68287)])
theorem t36661_ok : checkTreeNode 12 85 9 [1,0,0,7,8,4,0,6,0,3,2] [] [] t36661 = true := by
  dsimp only [t36661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68283_ok,t68284_ok,t68285_ok,t68286_ok,t68287_ok]
  decide +kernel
def t36660 : CertTree := (.branch false t68278 [(1,t68279),(4,t68280),(6,t68281),(8,t68282)])
theorem t36660_ok : checkTreeNode 12 85 9 [1,0,8,7,0,4,0,6,0,3,2] [] [] t36660 = true := by
  dsimp only [t36660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68278_ok,t68279_ok,t68280_ok,t68281_ok,t68282_ok]
  decide +kernel
def t36659 : CertTree := (.advance 0 2 t68277)
theorem t36659_ok : checkTreeNode 12 85 9 [1,8,0,7,0,4,0,6,0,3,2] [] [] t36659 = true := by
  dsimp only [t36659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68277_ok]
  decide +kernel
def t36658 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36658_ok : checkTreeNode 12 85 9 [1,0,0,7,0,4,0,6,0,3,2] [8] [] t36658 = true := by
  decide +kernel
def t18540 : CertTree := (.branch false t36696 [(1,t36697),(4,t36698),(5,t36699),(7,t36700),(8,t36701)])
theorem t18540_ok : checkTreeNode 12 85 8 [1,0,6,7,0,0,4,0,0,3,2] [] [] t18540 = true := by
  dsimp only [t18540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36696_ok,t36697_ok,t36698_ok,t36699_ok,t36700_ok,t36701_ok]
  decide +kernel
def t18539 : CertTree := (.advance 0 2 t36695)
theorem t18539_ok : checkTreeNode 12 85 8 [1,7,6,0,0,0,4,0,0,3,2] [] [] t18539 = true := by
  dsimp only [t18539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36695_ok]
  decide +kernel
def t18538 : CertTree := (.dual 48 [(2,p 0x2eb96839344f1883162882),(1,p 0x2eb9283913cd1483122082),(2,p 0x2eb9083913cd1083122082),(3,p 0xba2420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t18538_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,4,0,0,3,2] [7] [] t18538 = true := by
  decide +kernel
def t18529 : CertTree := (.dual 10001 [(1667,p 0x4c839869a48e1882),(833,p 0x3c739869a48e1882)] [])
theorem t18529_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,0,6,7,3,2] [] [] t18529 = true := by
  decide +kernel
def t18528 : CertTree := (.branch false t36670 [(1,t36671),(2,t36672),(3,t36673),(4,t36674),(8,t36675)])
theorem t18528_ok : checkTreeNode 12 85 8 [1,0,0,0,0,4,7,6,0,3,2] [] [] t18528 = true := by
  dsimp only [t18528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36670_ok,t36671_ok,t36672_ok,t36673_ok,t36674_ok,t36675_ok]
  decide +kernel
def t18527 : CertTree := (.branch false t36664 [(1,t36665),(2,t36666),(3,t36667),(6,t36668),(8,t36669)])
theorem t18527_ok : checkTreeNode 12 85 8 [1,0,0,0,7,4,0,6,0,3,2] [] [] t18527 = true := by
  dsimp only [t18527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36664_ok,t36665_ok,t36666_ok,t36667_ok,t36668_ok,t36669_ok]
  decide +kernel
def t18526 : CertTree := (.branch false t36658 [(1,t36659),(2,t36660),(4,t36661),(6,t36662),(8,t36663)])
theorem t18526_ok : checkTreeNode 12 85 8 [1,0,0,7,0,4,0,6,0,3,2] [] [] t18526 = true := by
  dsimp only [t18526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36658_ok,t36659_ok,t36660_ok,t36661_ok,t36662_ok,t36663_ok]
  decide +kernel
end Pure12L85
