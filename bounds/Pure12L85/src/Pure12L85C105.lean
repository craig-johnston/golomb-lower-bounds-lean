import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210089 : CertTree := (.conflictDup 3 5 8 11)
theorem t210089_ok : checkTreeNode 12 85 16 [6,1,12,11,9,8,10,4,15,3,2] [] [] t210089 = true := by
  decide +kernel
def t210088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210088_ok : checkTreeNode 12 85 16 [6,1,12,11,9,8,10,4,0,3,2] [15] [] t210088 = true := by
  decide +kernel
def t207662 : CertTree := (.branch false t210088 [(8,t210089)])
theorem t207662_ok : checkTreeNode 12 85 15 [6,1,12,11,9,8,10,4,0,3,2] [] [] t207662 = true := by
  dsimp only [t207662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210088_ok,t210089_ok]
  decide +kernel
def t207661 : CertTree := (.conflictDup 0 3 8 11)
theorem t207661_ok : checkTreeNode 12 85 15 [6,1,12,10,8,9,11,4,14,3,2] [] [] t207661 = true := by
  decide +kernel
def t207660 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t207660_ok : checkTreeNode 12 85 15 [6,1,12,10,8,9,11,4,0,3,2] [14] [] t207660 = true := by
  decide +kernel
def t200850 : CertTree := (.advance 6 8 t207662)
theorem t200850_ok : checkTreeNode 12 85 14 [6,1,12,11,9,8,10,4,0,3,2] [] [] t200850 = true := by
  dsimp only [t200850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207662_ok]
  decide +kernel
def t200849 : CertTree := (.conflictDup 0 3 8 11)
theorem t200849_ok : checkTreeNode 12 85 14 [6,1,11,0,8,9,10,4,13,3,2] [] [] t200849 = true := by
  decide +kernel
def t200848 : CertTree := (.conflictDup 0 4 4 8)
theorem t200848_ok : checkTreeNode 12 85 14 [6,1,11,13,8,9,10,4,0,3,2] [] [] t200848 = true := by
  decide +kernel
def t200847 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200847_ok : checkTreeNode 12 85 14 [6,1,11,0,8,9,10,4,0,3,2] [13] [] t200847 = true := by
  decide +kernel
def t200846 : CertTree := (.branch false t207660 [(8,t207661)])
theorem t200846_ok : checkTreeNode 12 85 14 [6,1,12,10,8,9,11,4,0,3,2] [] [] t200846 = true := by
  dsimp only [t200846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207660_ok,t207661_ok]
  decide +kernel
def t184953 : CertTree := (.conflictDup 4 6 8 11)
theorem t184953_ok : checkTreeNode 12 85 13 [6,1,0,11,9,8,10,4,12,3,2] [] [] t184953 = true := by
  decide +kernel
def t184952 : CertTree := (.advance 1 3 t200850)
theorem t184952_ok : checkTreeNode 12 85 13 [6,1,12,11,9,8,10,4,0,3,2] [] [] t184952 = true := by
  dsimp only [t184952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200850_ok]
  decide +kernel
def t184951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184951_ok : checkTreeNode 12 85 13 [6,1,0,11,9,8,10,4,0,3,2] [12] [] t184951 = true := by
  decide +kernel
def t184950 : CertTree := (.conflictDup 4 6 7 10)
theorem t184950_ok : checkTreeNode 12 85 13 [6,1,0,9,11,8,10,4,12,3,2] [] [] t184950 = true := by
  decide +kernel
def t184949 : CertTree := (.conflictDup 1 4 5 8)
theorem t184949_ok : checkTreeNode 12 85 13 [6,1,12,9,11,8,10,4,0,3,2] [] [] t184949 = true := by
  decide +kernel
def t184948 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184948_ok : checkTreeNode 12 85 13 [6,1,0,9,11,8,10,4,0,3,2] [12] [] t184948 = true := by
  decide +kernel
def t184947 : CertTree := (.branch false t200847 [(3,t200848),(8,t200849)])
theorem t184947_ok : checkTreeNode 12 85 13 [6,1,11,0,8,9,10,4,0,3,2] [] [] t184947 = true := by
  dsimp only [t184947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200847_ok,t200848_ok,t200849_ok]
  decide +kernel
def t184946 : CertTree := (.conflictDup 4 6 8 11)
theorem t184946_ok : checkTreeNode 12 85 13 [6,1,0,10,8,9,11,4,12,3,2] [] [] t184946 = true := by
  decide +kernel
def t184945 : CertTree := (.advance 1 3 t200846)
theorem t184945_ok : checkTreeNode 12 85 13 [6,1,12,10,8,9,11,4,0,3,2] [] [] t184945 = true := by
  dsimp only [t184945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200846_ok]
  decide +kernel
def t184944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184944_ok : checkTreeNode 12 85 13 [6,1,0,10,8,9,11,4,0,3,2] [12] [] t184944 = true := by
  decide +kernel
def t184943 : CertTree := (.conflictDup 3 5 8 11)
theorem t184943_ok : checkTreeNode 12 85 13 [6,1,0,9,8,10,11,4,12,3,2] [] [] t184943 = true := by
  decide +kernel
def t184942 : CertTree := (.conflictDup 2 4 5 7)
theorem t184942_ok : checkTreeNode 12 85 13 [6,1,12,9,8,10,11,4,0,3,2] [] [] t184942 = true := by
  decide +kernel
def t184941 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184941_ok : checkTreeNode 12 85 13 [6,1,0,9,8,10,11,4,0,3,2] [12] [] t184941 = true := by
  decide +kernel
def t184940 : CertTree := (.conflictDup 6 8 8 10)
theorem t184940_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,11,4,12,3,2] [] [] t184940 = true := by
  decide +kernel
def t184939 : CertTree := (.conflictDup 2 4 5 7)
theorem t184939_ok : checkTreeNode 12 85 13 [6,1,12,8,10,9,11,4,0,3,2] [] [] t184939 = true := by
  decide +kernel
def t184938 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184938_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,11,4,0,3,2] [12] [] t184938 = true := by
  decide +kernel
def t184937 : CertTree := (.conflictDup 3 5 8 11)
theorem t184937_ok : checkTreeNode 12 85 13 [6,1,0,8,9,10,11,4,12,3,2] [] [] t184937 = true := by
  decide +kernel
def t184936 : CertTree := (.conflictDup 1 4 5 7)
theorem t184936_ok : checkTreeNode 12 85 13 [6,1,12,8,9,10,11,4,0,3,2] [] [] t184936 = true := by
  decide +kernel
def t184935 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184935_ok : checkTreeNode 12 85 13 [6,1,0,8,9,10,11,4,0,3,2] [12] [] t184935 = true := by
  decide +kernel
def t155791 : CertTree := (.conflictDup 4 6 7 10)
theorem t155791_ok : checkTreeNode 12 85 12 [6,1,0,0,10,8,9,4,11,3,2] [] [] t155791 = true := by
  decide +kernel
def t155790 : CertTree := (.conflictDup 3 5 5 8)
theorem t155790_ok : checkTreeNode 12 85 12 [6,1,0,11,10,8,9,4,0,3,2] [] [] t155790 = true := by
  decide +kernel
def t155789 : CertTree := (.conflictDup 0 3 4 6)
theorem t155789_ok : checkTreeNode 12 85 12 [6,1,11,0,10,8,9,4,0,3,2] [] [] t155789 = true := by
  decide +kernel
def t155788 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155788_ok : checkTreeNode 12 85 12 [6,1,0,0,10,8,9,4,0,3,2] [11] [] t155788 = true := by
  decide +kernel
def t155787 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155787_ok : checkTreeNode 12 85 12 [6,1,0,10,0,8,9,4,11,3,2] [] [] t155787 = true := by
  decide +kernel
def t155786 : CertTree := (.conflictDup 3 5 5 8)
theorem t155786_ok : checkTreeNode 12 85 12 [6,1,0,10,11,8,9,4,0,3,2] [] [] t155786 = true := by
  decide +kernel
def t155785 : CertTree := (.conflictDup 2 4 5 8)
theorem t155785_ok : checkTreeNode 12 85 12 [6,1,11,10,0,8,9,4,0,3,2] [] [] t155785 = true := by
  decide +kernel
def t155784 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155784_ok : checkTreeNode 12 85 12 [6,1,0,10,0,8,9,4,0,3,2] [11] [] t155784 = true := by
  decide +kernel
def t155783 : CertTree := (.conflictDup 6 8 8 10)
theorem t155783_ok : checkTreeNode 12 85 12 [6,1,0,0,9,8,10,4,11,3,2] [] [] t155783 = true := by
  decide +kernel
def t155782 : CertTree := (.branch false t184951 [(2,t184952),(8,t184953)])
theorem t155782_ok : checkTreeNode 12 85 12 [6,1,0,11,9,8,10,4,0,3,2] [] [] t155782 = true := by
  dsimp only [t155782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184951_ok,t184952_ok,t184953_ok]
  decide +kernel
def t155781 : CertTree := (.conflictDup 0 3 5 7)
theorem t155781_ok : checkTreeNode 12 85 12 [6,1,11,0,9,8,10,4,0,3,2] [] [] t155781 = true := by
  decide +kernel
def t155780 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155780_ok : checkTreeNode 12 85 12 [6,1,0,0,9,8,10,4,0,3,2] [11] [] t155780 = true := by
  decide +kernel
def t155779 : CertTree := (.dual 4 [(1,p 0x2241cc24318818c2)] [])
theorem t155779_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,0,4,11,3,2] [] [] t155779 = true := by
  decide +kernel
def t155778 : CertTree := (.conflictDup 3 5 5 7)
theorem t155778_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,11,4,0,3,2] [] [] t155778 = true := by
  decide +kernel
def t155777 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t155777_ok : checkTreeNode 12 85 12 [6,1,11,10,9,8,0,4,0,3,2] [] [] t155777 = true := by
  decide +kernel
def t155776 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155776_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,0,4,0,3,2] [11] [] t155776 = true := by
  decide +kernel
def t155775 : CertTree := (.conflictDup 6 8 8 10)
theorem t155775_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,10,4,11,3,2] [] [] t155775 = true := by
  decide +kernel
def t155774 : CertTree := (.branch false t184948 [(2,t184949),(8,t184950)])
theorem t155774_ok : checkTreeNode 12 85 12 [6,1,0,9,11,8,10,4,0,3,2] [] [] t155774 = true := by
  dsimp only [t155774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184948_ok,t184949_ok,t184950_ok]
  decide +kernel
def t155773 : CertTree := (.conflictDup 0 3 5 7)
theorem t155773_ok : checkTreeNode 12 85 12 [6,1,11,9,0,8,10,4,0,3,2] [] [] t155773 = true := by
  decide +kernel
def t155772 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155772_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,10,4,0,3,2] [11] [] t155772 = true := by
  decide +kernel
def t155771 : CertTree := (.conflictDup 4 6 7 10)
theorem t155771_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,0,4,11,3,2] [] [] t155771 = true := by
  decide +kernel
def t155770 : CertTree := (.conflictDup 3 5 5 7)
theorem t155770_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,11,4,0,3,2] [] [] t155770 = true := by
  decide +kernel
def t155769 : CertTree := (.conflictDup 0 3 4 6)
theorem t155769_ok : checkTreeNode 12 85 12 [6,1,11,9,10,8,0,4,0,3,2] [] [] t155769 = true := by
  decide +kernel
def t155768 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155768_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,0,4,0,3,2] [11] [] t155768 = true := by
  decide +kernel
def t155767 : CertTree := (.conflictDup 6 8 8 10)
theorem t155767_ok : checkTreeNode 12 85 12 [6,1,0,0,8,9,10,4,11,3,2] [] [] t155767 = true := by
  decide +kernel
def t155766 : CertTree := (.conflictDup 3 5 5 7)
theorem t155766_ok : checkTreeNode 12 85 12 [6,1,0,11,8,9,10,4,0,3,2] [] [] t155766 = true := by
  decide +kernel
def t155765 : CertTree := (.advance 1 3 t184947)
theorem t155765_ok : checkTreeNode 12 85 12 [6,1,11,0,8,9,10,4,0,3,2] [] [] t155765 = true := by
  dsimp only [t155765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184947_ok]
  decide +kernel
def t155764 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155764_ok : checkTreeNode 12 85 12 [6,1,0,0,8,9,10,4,0,3,2] [11] [] t155764 = true := by
  decide +kernel
def t155763 : CertTree := (.conflictDup 3 5 7 10)
theorem t155763_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,0,4,11,3,2] [] [] t155763 = true := by
  decide +kernel
def t155762 : CertTree := (.branch false t184944 [(2,t184945),(8,t184946)])
theorem t155762_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,11,4,0,3,2] [] [] t155762 = true := by
  dsimp only [t155762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184944_ok,t184945_ok,t184946_ok]
  decide +kernel
def t155761 : CertTree := (.conflictDup 0 3 3 5)
theorem t155761_ok : checkTreeNode 12 85 12 [6,1,11,10,8,9,0,4,0,3,2] [] [] t155761 = true := by
  decide +kernel
def t155760 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155760_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,0,4,0,3,2] [11] [] t155760 = true := by
  decide +kernel
def t155759 : CertTree := (.conflictDup 4 6 7 10)
theorem t155759_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,0,4,11,3,2] [] [] t155759 = true := by
  decide +kernel
def t155758 : CertTree := (.branch false t184941 [(2,t184942),(8,t184943)])
theorem t155758_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,11,4,0,3,2] [] [] t155758 = true := by
  dsimp only [t155758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184941_ok,t184942_ok,t184943_ok]
  decide +kernel
def t155757 : CertTree := (.conflictDup 0 3 4 6)
theorem t155757_ok : checkTreeNode 12 85 12 [6,1,11,9,8,10,0,4,0,3,2] [] [] t155757 = true := by
  decide +kernel
def t155756 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155756_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,0,4,0,3,2] [11] [] t155756 = true := by
  decide +kernel
def t155755 : CertTree := (.conflictDup 6 8 8 10)
theorem t155755_ok : checkTreeNode 12 85 12 [6,1,0,8,0,9,10,4,11,3,2] [] [] t155755 = true := by
  decide +kernel
def t155754 : CertTree := (.conflictDup 3 5 5 7)
theorem t155754_ok : checkTreeNode 12 85 12 [6,1,0,8,11,9,10,4,0,3,2] [] [] t155754 = true := by
  decide +kernel
def t155753 : CertTree := (.conflictDup 2 4 5 7)
theorem t155753_ok : checkTreeNode 12 85 12 [6,1,11,8,0,9,10,4,0,3,2] [] [] t155753 = true := by
  decide +kernel
def t155752 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155752_ok : checkTreeNode 12 85 12 [6,1,0,8,0,9,10,4,0,3,2] [11] [] t155752 = true := by
  decide +kernel
def t155751 : CertTree := (.conflictDup 3 5 7 10)
theorem t155751_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,0,4,11,3,2] [] [] t155751 = true := by
  decide +kernel
def t155750 : CertTree := (.branch false t184938 [(2,t184939),(8,t184940)])
theorem t155750_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,11,4,0,3,2] [] [] t155750 = true := by
  dsimp only [t155750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184938_ok,t184939_ok,t184940_ok]
  decide +kernel
def t155749 : CertTree := (.conflictDup 2 4 4 6)
theorem t155749_ok : checkTreeNode 12 85 12 [6,1,11,8,10,9,0,4,0,3,2] [] [] t155749 = true := by
  decide +kernel
def t155748 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155748_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,0,4,0,3,2] [11] [] t155748 = true := by
  decide +kernel
def t155747 : CertTree := (.dual 4 [(1,p 0x2241cc24318818c2)] [])
theorem t155747_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,0,4,11,3,2] [] [] t155747 = true := by
  decide +kernel
def t155746 : CertTree := (.branch false t184935 [(2,t184936),(8,t184937)])
theorem t155746_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,11,4,0,3,2] [] [] t155746 = true := by
  dsimp only [t155746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184935_ok,t184936_ok,t184937_ok]
  decide +kernel
def t155745 : CertTree := (.conflictDup 2 4 4 6)
theorem t155745_ok : checkTreeNode 12 85 12 [6,1,11,8,9,10,0,4,0,3,2] [] [] t155745 = true := by
  decide +kernel
def t155744 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t155744_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,0,4,0,3,2] [11] [] t155744 = true := by
  decide +kernel
def t115679 : CertTree := (.conflictDup 6 8 8 10)
theorem t115679_ok : checkTreeNode 12 85 11 [6,1,0,0,0,8,9,4,10,3,2] [] [] t115679 = true := by
  decide +kernel
def t115678 : CertTree := (.branch false t155788 [(2,t155789),(3,t155790),(8,t155791)])
theorem t115678_ok : checkTreeNode 12 85 11 [6,1,0,0,10,8,9,4,0,3,2] [] [] t115678 = true := by
  dsimp only [t115678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155788_ok,t155789_ok,t155790_ok,t155791_ok]
  decide +kernel
def t115677 : CertTree := (.branch false t155784 [(2,t155785),(4,t155786),(8,t155787)])
theorem t115677_ok : checkTreeNode 12 85 11 [6,1,0,10,0,8,9,4,0,3,2] [] [] t115677 = true := by
  dsimp only [t115677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155784_ok,t155785_ok,t155786_ok,t155787_ok]
  decide +kernel
def t115676 : CertTree := (.conflictDup 0 3 5 7)
theorem t115676_ok : checkTreeNode 12 85 11 [6,1,10,0,0,8,9,4,0,3,2] [] [] t115676 = true := by
  decide +kernel
def t115675 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t115675_ok : checkTreeNode 12 85 11 [6,1,0,0,0,8,9,4,0,3,2] [10] [] t115675 = true := by
  decide +kernel
def t115674 : CertTree := (.conflictDup 4 6 7 10)
theorem t115674_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,0,4,10,3,2] [] [] t115674 = true := by
  decide +kernel
def t115673 : CertTree := (.branch false t155780 [(2,t155781),(3,t155782),(8,t155783)])
theorem t115673_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,10,4,0,3,2] [] [] t115673 = true := by
  dsimp only [t115673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155780_ok,t155781_ok,t155782_ok,t155783_ok]
  decide +kernel
def t115672 : CertTree := (.branch false t155776 [(2,t155777),(6,t155778),(8,t155779)])
theorem t115672_ok : checkTreeNode 12 85 11 [6,1,0,10,9,8,0,4,0,3,2] [] [] t115672 = true := by
  dsimp only [t115672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155776_ok,t155777_ok,t155778_ok,t155779_ok]
  decide +kernel
def t115671 : CertTree := (.conflictDup 0 3 4 6)
theorem t115671_ok : checkTreeNode 12 85 11 [6,1,10,0,9,8,0,4,0,3,2] [] [] t115671 = true := by
  decide +kernel
def t115670 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115670_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,0,4,0,3,2] [10] [] t115670 = true := by
  decide +kernel
def t115669 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115669_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,0,4,10,3,2] [] [] t115669 = true := by
  decide +kernel
def t115668 : CertTree := (.branch false t155772 [(2,t155773),(4,t155774),(8,t155775)])
theorem t115668_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,10,4,0,3,2] [] [] t115668 = true := by
  dsimp only [t115668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155772_ok,t155773_ok,t155774_ok,t155775_ok]
  decide +kernel
def t115667 : CertTree := (.branch false t155768 [(2,t155769),(6,t155770),(8,t155771)])
theorem t115667_ok : checkTreeNode 12 85 11 [6,1,0,9,10,8,0,4,0,3,2] [] [] t115667 = true := by
  dsimp only [t115667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155768_ok,t155769_ok,t155770_ok,t155771_ok]
  decide +kernel
def t115666 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t115666_ok : checkTreeNode 12 85 11 [6,1,10,9,0,8,0,4,0,3,2] [] [] t115666 = true := by
  decide +kernel
def t115665 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115665_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,0,4,0,3,2] [10] [] t115665 = true := by
  decide +kernel
def t115664 : CertTree := (.conflictDup 4 6 7 10)
theorem t115664_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,0,4,10,3,2] [] [] t115664 = true := by
  decide +kernel
def t115663 : CertTree := (.branch false t155764 [(2,t155765),(3,t155766),(8,t155767)])
theorem t115663_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,10,4,0,3,2] [] [] t115663 = true := by
  dsimp only [t115663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155764_ok,t155765_ok,t155766_ok,t155767_ok]
  decide +kernel
def t115662 : CertTree := (.branch false t155760 [(2,t155761),(6,t155762),(8,t155763)])
theorem t115662_ok : checkTreeNode 12 85 11 [6,1,0,10,8,9,0,4,0,3,2] [] [] t115662 = true := by
  dsimp only [t115662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155760_ok,t155761_ok,t155762_ok,t155763_ok]
  decide +kernel
def t115661 : CertTree := (.conflictDup 0 3 4 6)
theorem t115661_ok : checkTreeNode 12 85 11 [6,1,10,0,8,9,0,4,0,3,2] [] [] t115661 = true := by
  decide +kernel
def t115660 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115660_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,0,4,0,3,2] [10] [] t115660 = true := by
  decide +kernel
def t115659 : CertTree := (.conflictDup 3 5 7 10)
theorem t115659_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,0,4,10,3,2] [] [] t115659 = true := by
  decide +kernel
def t115658 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115658_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,10,4,0,3,2] [] [] t115658 = true := by
  decide +kernel
def t115657 : CertTree := (.branch false t155756 [(2,t155757),(6,t155758),(8,t155759)])
theorem t115657_ok : checkTreeNode 12 85 11 [6,1,0,9,8,10,0,4,0,3,2] [] [] t115657 = true := by
  dsimp only [t115657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155756_ok,t155757_ok,t155758_ok,t155759_ok]
  decide +kernel
def t115656 : CertTree := (.conflictDup 0 3 3 5)
theorem t115656_ok : checkTreeNode 12 85 11 [6,1,10,9,8,0,0,4,0,3,2] [] [] t115656 = true := by
  decide +kernel
def t115655 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115655_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,0,4,0,3,2] [10] [] t115655 = true := by
  decide +kernel
def t115654 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115654_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,0,4,10,3,2] [] [] t115654 = true := by
  decide +kernel
def t115653 : CertTree := (.branch false t155752 [(2,t155753),(4,t155754),(8,t155755)])
theorem t115653_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,10,4,0,3,2] [] [] t115653 = true := by
  dsimp only [t115653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155752_ok,t155753_ok,t155754_ok,t155755_ok]
  decide +kernel
def t115652 : CertTree := (.branch false t155748 [(2,t155749),(6,t155750),(8,t155751)])
theorem t115652_ok : checkTreeNode 12 85 11 [6,1,0,8,10,9,0,4,0,3,2] [] [] t115652 = true := by
  dsimp only [t115652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155748_ok,t155749_ok,t155750_ok,t155751_ok]
  decide +kernel
def t115651 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t115651_ok : checkTreeNode 12 85 11 [6,1,10,8,0,9,0,4,0,3,2] [] [] t115651 = true := by
  decide +kernel
def t115650 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t115650_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,0,4,0,3,2] [10] [] t115650 = true := by
  decide +kernel
def t115649 : CertTree := (.conflictDup 3 5 7 10)
theorem t115649_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,0,4,10,3,2] [] [] t115649 = true := by
  decide +kernel
def t115648 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115648_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,10,4,0,3,2] [] [] t115648 = true := by
  decide +kernel
def t115647 : CertTree := (.branch false t155744 [(2,t155745),(6,t155746),(8,t155747)])
theorem t115647_ok : checkTreeNode 12 85 11 [6,1,0,8,9,10,0,4,0,3,2] [] [] t115647 = true := by
  dsimp only [t115647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155744_ok,t155745_ok,t155746_ok,t155747_ok]
  decide +kernel
def t115646 : CertTree := (.conflictDup 0 3 3 5)
theorem t115646_ok : checkTreeNode 12 85 11 [6,1,10,8,9,0,0,4,0,3,2] [] [] t115646 = true := by
  decide +kernel
def t115645 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t115645_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,0,4,0,3,2] [10] [] t115645 = true := by
  decide +kernel
def t76349 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t76349_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,0,4,9,3,2] [] [] t76349 = true := by
  decide +kernel
def t76348 : CertTree := (.branch false t115675 [(2,t115676),(3,t115677),(4,t115678),(8,t115679)])
theorem t76348_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,9,4,0,3,2] [] [] t76348 = true := by
  dsimp only [t76348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115675_ok,t115676_ok,t115677_ok,t115678_ok,t115679_ok]
  decide +kernel
def t76347 : CertTree := (.branch false t115670 [(2,t115671),(3,t115672),(6,t115673),(8,t115674)])
theorem t76347_ok : checkTreeNode 12 85 10 [6,1,0,0,9,8,0,4,0,3,2] [] [] t76347 = true := by
  dsimp only [t76347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115670_ok,t115671_ok,t115672_ok,t115673_ok,t115674_ok]
  decide +kernel
def t76346 : CertTree := (.branch false t115665 [(2,t115666),(4,t115667),(6,t115668),(8,t115669)])
theorem t76346_ok : checkTreeNode 12 85 10 [6,1,0,9,0,8,0,4,0,3,2] [] [] t76346 = true := by
  dsimp only [t76346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115665_ok,t115666_ok,t115667_ok,t115668_ok,t115669_ok]
  decide +kernel
def t76345 : CertTree := (.dual 10002 [(1667,p 0x5cb4a0890730d2c420c2104),(3333,p 0x1ce7162108)] [])
theorem t76345_ok : checkTreeNode 12 85 10 [6,1,9,0,0,8,0,4,0,3,2] [] [] t76345 = true := by
  decide +kernel
def t76344 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t76344_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,0,4,0,3,2] [9] [] t76344 = true := by
  decide +kernel
def t76343 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t76343_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,0,4,9,3,2] [] [] t76343 = true := by
  decide +kernel
def t76342 : CertTree := (.dual 10000 [(1111,p 0xb96940b49c890628d2c518820c2),(556,p 0x631848e18c4),(555,p 0x63182108)] [])
theorem t76342_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,9,4,0,3,2] [] [] t76342 = true := by
  decide +kernel
def t76341 : CertTree := (.branch false t115660 [(2,t115661),(3,t115662),(6,t115663),(8,t115664)])
theorem t76341_ok : checkTreeNode 12 85 10 [6,1,0,0,8,9,0,4,0,3,2] [] [] t76341 = true := by
  dsimp only [t76341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115660_ok,t115661_ok,t115662_ok,t115663_ok,t115664_ok]
  decide +kernel
def t76340 : CertTree := (.branch false t115655 [(2,t115656),(5,t115657),(6,t115658),(8,t115659)])
theorem t76340_ok : checkTreeNode 12 85 10 [6,1,0,9,8,0,0,4,0,3,2] [] [] t76340 = true := by
  dsimp only [t76340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115655_ok,t115656_ok,t115657_ok,t115658_ok,t115659_ok]
  decide +kernel
def t76339 : CertTree := (.dual 10002 [(1667,p 0x5cb4a08a2318a2c420c2104),(3333,p 0x3c63182108)] [])
theorem t76339_ok : checkTreeNode 12 85 10 [6,1,9,0,8,0,0,4,0,3,2] [] [] t76339 = true := by
  decide +kernel
def t76338 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t76338_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,0,4,0,3,2] [9] [] t76338 = true := by
  decide +kernel
def t76337 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t76337_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,0,4,9,3,2] [] [] t76337 = true := by
  decide +kernel
def t76336 : CertTree := (.dual 10000 [(1111,p 0xb96940b49c8a231482c518820c2),(556,p 0xd14a50e18c4),(555,p 0x1a294a)] [])
theorem t76336_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,9,4,0,3,2] [] [] t76336 = true := by
  decide +kernel
def t76335 : CertTree := (.branch false t115650 [(2,t115651),(4,t115652),(6,t115653),(8,t115654)])
theorem t76335_ok : checkTreeNode 12 85 10 [6,1,0,8,0,9,0,4,0,3,2] [] [] t76335 = true := by
  dsimp only [t76335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115650_ok,t115651_ok,t115652_ok,t115653_ok,t115654_ok]
  decide +kernel
def t76334 : CertTree := (.branch false t115645 [(2,t115646),(5,t115647),(6,t115648),(8,t115649)])
theorem t76334_ok : checkTreeNode 12 85 10 [6,1,0,8,9,0,0,4,0,3,2] [] [] t76334 = true := by
  dsimp only [t76334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115645_ok,t115646_ok,t115647_ok,t115648_ok,t115649_ok]
  decide +kernel
def t76333 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t76333_ok : checkTreeNode 12 85 10 [6,1,9,8,0,0,0,4,0,3,2] [] [] t76333 = true := by
  decide +kernel
def t76332 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t76332_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,0,4,0,3,2] [9] [] t76332 = true := by
  decide +kernel
def t41163 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t41163_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,0,4,8,3,2] [] [] t41163 = true := by
  decide +kernel
def t41162 : CertTree := (.dual 10000 [(1111,p 0x172d2816939144d2c518820c2),(556,p 0x69648e18c4),(555,p 0x6962108)] [])
theorem t41162_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,8,4,0,3,2] [] [] t41162 = true := by
  decide +kernel
def t41161 : CertTree := (.branch false t76344 [(2,t76345),(3,t76346),(4,t76347),(6,t76348),(8,t76349)])
theorem t41161_ok : checkTreeNode 12 85 9 [6,1,0,0,0,8,0,4,0,3,2] [] [] t41161 = true := by
  dsimp only [t41161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76344_ok,t76345_ok,t76346_ok,t76347_ok,t76348_ok,t76349_ok]
  decide +kernel
def t41160 : CertTree := (.branch false t76338 [(2,t76339),(3,t76340),(5,t76341),(6,t76342),(8,t76343)])
theorem t41160_ok : checkTreeNode 12 85 9 [6,1,0,0,8,0,0,4,0,3,2] [] [] t41160 = true := by
  dsimp only [t41160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76338_ok,t76339_ok,t76340_ok,t76341_ok,t76342_ok,t76343_ok]
  decide +kernel
def t41159 : CertTree := (.branch false t76332 [(2,t76333),(4,t76334),(5,t76335),(6,t76336),(8,t76337)])
theorem t41159_ok : checkTreeNode 12 85 9 [6,1,0,8,0,0,0,4,0,3,2] [] [] t41159 = true := by
  dsimp only [t41159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76332_ok,t76333_ok,t76334_ok,t76335_ok,t76336_ok,t76337_ok]
  decide +kernel
def t41158 : CertTree := (.dual 10003 [(1429,p 0x172d282689e68a41842082102),(1428,p 0x79a294a)] [])
theorem t41158_ok : checkTreeNode 12 85 9 [6,1,8,0,0,0,0,4,0,3,2] [] [] t41158 = true := by
  decide +kernel
def t41157 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t41157_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,0,4,0,3,2] [8] [] t41157 = true := by
  decide +kernel
def t20241 : CertTree := (.branch false t41157 [(2,t41158),(3,t41159),(4,t41160),(5,t41161),(6,t41162),(8,t41163)])
theorem t20241_ok : checkTreeNode 12 85 8 [6,1,0,0,0,0,0,4,0,3,2] [] [] t20241 = true := by
  dsimp only [t20241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41157_ok,t41158_ok,t41159_ok,t41160_ok,t41161_ok,t41162_ok,t41163_ok]
  decide +kernel
def t9210 : CertTree := (.dual 48 [(2,p 0xba689e68a310b),(1,p 0x9a279a5883109),(2,p 0x8a279a4883109),(3,p 0x89e6963863107),(1,p 0x79a5884205),(15,p 0x3)] [])
theorem t9210_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,0,4,6,3,2] [] [] t9210 = true := by
  decide +kernel
def t9209 : CertTree := (.dual 10003 [(323,p 0x2e5a502d272a89e68a310b),(322,p 0x2e5a502d272689e68a310b),(323,p 0x2e5a502d272689a58a3109),(322,p 0x1e5923863107)] [])
theorem t9209_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,6,4,0,3,2] [] [] t9209 = true := by
  decide +kernel
def t9208 : CertTree := (.dual 10001 [(233,p 0x2e5a505cb3988a268c310b),(232,p 0x2e5a504c839889a58a3109),(930,p 0x2e5a5044839879a4883107),(465,p 0x739c5923863105)] [])
theorem t9208_ok : checkTreeNode 12 85 7 [0,1,0,0,0,6,0,4,0,3,2] [] [] t9208 = true := by
  decide +kernel
def t9207 : CertTree := (.dual 10003 [(455,p 0x2e5a5055120c51a58a3109),(454,p 0x2e5a504d120c51a58a3109),(455,p 0x2e5a504d120c51a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t9207_ok : checkTreeNode 12 85 7 [0,1,0,0,6,0,0,4,0,3,2] [] [] t9207 = true := by
  decide +kernel
def t9206 : CertTree := (.dual 10003 [(455,p 0x2e5a5055144629058a3109),(454,p 0x2e5a504d144629058a3109),(455,p 0x2e5a504d14462904883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t9206_ok : checkTreeNode 12 85 7 [0,1,0,6,0,0,0,4,0,3,2] [] [] t9206 = true := by
  decide +kernel
def t9205 : CertTree := (.dual 10003 [(455,p 0x2e5a5055144d14830a4109),(454,p 0x2e5a504d144d14830a4109),(455,p 0x2e5a504d144d1083084109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t9205_ok : checkTreeNode 12 85 7 [0,1,6,0,0,0,0,4,0,3,2] [] [] t9205 = true := by
  decide +kernel
def t9204 : CertTree := (.advance 0 2 t20241)
theorem t9204_ok : checkTreeNode 12 85 7 [6,1,0,0,0,0,0,4,0,3,2] [] [] t9204 = true := by
  dsimp only [t9204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20241_ok]
  decide +kernel
def t9203 : CertTree := (.dual 48 [(2,p 0x5cb4a0ba689e68a310b),(1,p 0x5cb4a09a279a5883109),(2,p 0x5cb4a08a279a4883109),(3,p 0xb4a489e6963863107),(1,p 0x79a5884205),(15,p 0x3)] [])
theorem t9203_ok : checkTreeNode 12 85 7 [0,1,0,0,0,0,0,4,0,3,2] [6] [] t9203 = true := by
  decide +kernel
def t3621 : CertTree := (.branch false t9203 [(0,t9204),(2,t9205),(3,t9206),(4,t9207),(5,t9208),(6,t9209),(8,t9210)])
theorem t3621_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,0,4,0,3,2] [] [] t3621 = true := by
  dsimp only [t3621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9203_ok,t9204_ok,t9205_ok,t9206_ok,t9207_ok,t9208_ok,t9209_ok,t9210_ok]
  decide +kernel
def t1144 : CertTree := (.dual 10001 [(60,p 0xbaeba689e39481ca3162882),(181,p 0xbaeba689e39481ca3122082),(964,p 0xbaeba689e314814a3122082),(60,p 0xbaeaa689e314814a3122082),(181,p 0xbae9a289e314814a3122082),(120,p 0x5d74513cd14a4122082),(121,p 0x174d144f14a50e1882)] [])
theorem t1144_ok : checkTreeNode 12 85 5 [2,0,1,4,0,0,0,0,0,0,3] [] [] t1144 = true := by
  decide +kernel
def t1143 : CertTree := (.dual 10000 [(312,p 0xbaeba689e68c41852082902),(313,p 0xbae9a689e58a41842082102),(625,p 0xbaa9a279a48841842082102),(2500,p 0xba689e6962108),(1875,p 0x9a279a294a)] [])
theorem t1143_ok : checkTreeNode 12 85 5 [2,4,1,0,0,0,0,0,0,0,3] [] [] t1143 = true := by
  decide +kernel
def t1142 : CertTree := (.dual 48 [(2,p 0x175d75d344f1883162882),(1,p 0x175d74d13cd1483122082),(2,p 0x175d74513cd1083122082),(3,p 0x5d74513cd14840e1882),(1,p 0x5a9444f34b10840a1082)] [])
theorem t1142_ok : checkTreeNode 12 85 5 [2,0,1,0,0,0,0,0,0,0,3] [4] [] t1142 = true := by
  decide +kernel
def t1105 : CertTree := (.dual 10 [(1,p 0x2e9a279a5883109),(1,p 0x2289e6963863107),(1,p 0x2279a5884205),(1,p 0x3)] [])
theorem t1105_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,0,4,3,2] [] [] t1105 = true := by
  decide +kernel
def t1104 : CertTree := (.advance 9 11 t3621)
theorem t1104_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,4,0,3,2] [] [] t1104 = true := by
  dsimp only [t1104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3621_ok]
  decide +kernel
end Pure12L85
