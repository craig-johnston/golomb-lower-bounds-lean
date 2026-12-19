import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228597 : CertTree := (.conflictDup 0 4 6 9)
theorem t228597_ok : checkTreeNode 11 72 17 [1,3,6,16,2,12,11,7,8,5] [] [] t228597 = true := by
  decide +kernel
def t228596 : CertTree := (.dual 1 [] [])
theorem t228596_ok : checkTreeNode 11 72 17 [1,3,6,0,2,12,11,7,8,5] [16] [] t228596 = true := by
  decide +kernel
def t228595 : CertTree := (.conflictDup 2 4 7 10)
theorem t228595_ok : checkTreeNode 11 72 17 [1,3,9,16,2,8,7,14,5,6] [] [] t228595 = true := by
  decide +kernel
def t228594 : CertTree := (.dual 1 [] [])
theorem t228594_ok : checkTreeNode 11 72 17 [1,3,9,0,2,8,7,14,5,6] [16] [] t228594 = true := by
  decide +kernel
def t226055 : CertTree := (.branch false t228596 [(3,t228597)])
theorem t226055_ok : checkTreeNode 11 72 16 [1,3,6,0,2,12,11,7,8,5] [] [] t226055 = true := by
  dsimp only [t226055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228596_ok,t228597_ok]
  decide +kernel
def t226054 : CertTree := (.branch false t228594 [(3,t228595)])
theorem t226054_ok : checkTreeNode 11 72 16 [1,3,9,0,2,8,7,14,5,6] [] [] t226054 = true := by
  dsimp only [t226054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228594_ok,t228595_ok]
  decide +kernel
def t226053 : CertTree := (.conflictDup 0 3 7 10)
theorem t226053_ok : checkTreeNode 11 72 16 [1,3,15,7,2,12,10,8,5,6] [] [] t226053 = true := by
  decide +kernel
def t226052 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t226052_ok : checkTreeNode 11 72 16 [1,3,0,7,2,12,10,8,5,6] [15] [] t226052 = true := by
  decide +kernel
def t220795 : CertTree := (.advance 7 9 t226055)
theorem t220795_ok : checkTreeNode 11 72 15 [1,3,6,0,2,12,11,7,8,5] [] [] t220795 = true := by
  dsimp only [t220795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226055_ok]
  decide +kernel
def t220794 : CertTree := (.conflictDup 0 3 7 10)
theorem t220794_ok : checkTreeNode 11 72 15 [1,3,14,13,2,8,9,7,5,6] [] [] t220794 = true := by
  decide +kernel
def t220793 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220793_ok : checkTreeNode 11 72 15 [1,3,0,13,2,8,9,7,5,6] [14] [] t220793 = true := by
  decide +kernel
def t220792 : CertTree := (.conflictDup 0 3 7 10)
theorem t220792_ok : checkTreeNode 11 72 15 [1,3,14,8,2,13,9,7,5,6] [] [] t220792 = true := by
  decide +kernel
def t220791 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t220791_ok : checkTreeNode 11 72 15 [1,3,0,8,2,13,9,7,5,6] [14] [] t220791 = true := by
  decide +kernel
def t220790 : CertTree := (.advance 5 7 t226054)
theorem t220790_ok : checkTreeNode 11 72 15 [1,3,9,0,2,8,7,14,5,6] [] [] t220790 = true := by
  dsimp only [t220790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226054_ok]
  decide +kernel
def t220789 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t220789_ok : checkTreeNode 11 72 15 [1,3,9,14,2,8,7,0,5,6] [] [] t220789 = true := by
  decide +kernel
def t220788 : CertTree := (.dual 4 [(1,p 0xa4202908),(1,p 0x84202908)] [])
theorem t220788_ok : checkTreeNode 11 72 15 [1,3,9,0,2,8,7,0,5,6] [14] [] t220788 = true := by
  decide +kernel
def t220787 : CertTree := (.conflictDup 2 4 7 10)
theorem t220787_ok : checkTreeNode 11 72 15 [1,3,14,10,2,7,8,13,5,6] [] [] t220787 = true := by
  decide +kernel
def t220786 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220786_ok : checkTreeNode 11 72 15 [1,3,0,10,2,7,8,13,5,6] [14] [] t220786 = true := by
  decide +kernel
def t220785 : CertTree := (.conflictDup 2 5 7 10)
theorem t220785_ok : checkTreeNode 11 72 15 [1,3,14,8,2,7,12,13,5,6] [] [] t220785 = true := by
  decide +kernel
def t220784 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220784_ok : checkTreeNode 11 72 15 [1,3,0,8,2,7,12,13,5,6] [14] [] t220784 = true := by
  decide +kernel
def t220783 : CertTree := (.branch false t226052 [(2,t226053)])
theorem t220783_ok : checkTreeNode 11 72 15 [1,3,0,7,2,12,10,8,5,6] [] [] t220783 = true := by
  dsimp only [t220783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226052_ok,t226053_ok]
  decide +kernel
def t220782 : CertTree := (.conflictDup 1 4 7 10)
theorem t220782_ok : checkTreeNode 11 72 15 [1,3,14,7,2,8,12,13,5,6] [] [] t220782 = true := by
  decide +kernel
def t220781 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220781_ok : checkTreeNode 11 72 15 [1,3,0,7,2,8,12,13,5,6] [14] [] t220781 = true := by
  decide +kernel
def t208814 : CertTree := (.conflictDup 4 6 7 9)
theorem t208814_ok : checkTreeNode 11 72 14 [1,3,6,0,2,13,11,8,7,5] [] [] t208814 = true := by
  decide +kernel
def t208813 : CertTree := (.conflictDup 3 5 7 9)
theorem t208813_ok : checkTreeNode 11 72 14 [1,3,6,13,2,0,11,8,7,5] [] [] t208813 = true := by
  decide +kernel
def t208812 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208812_ok : checkTreeNode 11 72 14 [1,3,6,0,2,0,11,8,7,5] [13] [] t208812 = true := by
  decide +kernel
def t208811 : CertTree := (.conflictDup 4 7 7 10)
theorem t208811_ok : checkTreeNode 11 72 14 [1,3,6,0,2,13,8,11,7,5] [] [] t208811 = true := by
  decide +kernel
def t208810 : CertTree := (.conflictDup 0 4 7 10)
theorem t208810_ok : checkTreeNode 11 72 14 [1,3,6,13,2,0,8,11,7,5] [] [] t208810 = true := by
  decide +kernel
def t208809 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208809_ok : checkTreeNode 11 72 14 [1,3,6,0,2,0,8,11,7,5] [13] [] t208809 = true := by
  decide +kernel
def t208808 : CertTree := (.advance 4 6 t220795)
theorem t208808_ok : checkTreeNode 11 72 14 [1,3,6,0,2,12,11,7,8,5] [] [] t208808 = true := by
  dsimp only [t208808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220795_ok]
  decide +kernel
def t208807 : CertTree := (.conflictDup 0 4 7 10)
theorem t208807_ok : checkTreeNode 11 72 14 [1,3,6,13,2,12,8,7,11,5] [] [] t208807 = true := by
  decide +kernel
def t208806 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t208806_ok : checkTreeNode 11 72 14 [1,3,6,0,2,12,8,7,11,5] [13] [] t208806 = true := by
  decide +kernel
def t208805 : CertTree := (.branch false t220793 [(2,t220794)])
theorem t208805_ok : checkTreeNode 11 72 14 [1,3,0,13,2,8,9,7,5,6] [] [] t208805 = true := by
  dsimp only [t208805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220793_ok,t220794_ok]
  decide +kernel
def t208804 : CertTree := (.conflictDup 1 3 6 8)
theorem t208804_ok : checkTreeNode 11 72 14 [1,3,13,0,2,8,9,7,5,6] [] [] t208804 = true := by
  decide +kernel
def t208803 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t208803_ok : checkTreeNode 11 72 14 [1,3,0,0,2,8,9,7,5,6] [13] [] t208803 = true := by
  decide +kernel
def t208802 : CertTree := (.branch false t220791 [(2,t220792)])
theorem t208802_ok : checkTreeNode 11 72 14 [1,3,0,8,2,13,9,7,5,6] [] [] t208802 = true := by
  dsimp only [t208802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220791_ok,t220792_ok]
  decide +kernel
def t208801 : CertTree := (.conflictDup 0 5 6 10)
theorem t208801_ok : checkTreeNode 11 72 14 [1,3,13,8,2,0,9,7,5,6] [] [] t208801 = true := by
  decide +kernel
def t208800 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t208800_ok : checkTreeNode 11 72 14 [1,3,0,8,2,0,9,7,5,6] [13] [] t208800 = true := by
  decide +kernel
def t208799 : CertTree := (.branch false t220788 [(3,t220789),(7,t220790)])
theorem t208799_ok : checkTreeNode 11 72 14 [1,3,9,0,2,8,7,0,5,6] [] [] t208799 = true := by
  dsimp only [t208799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220788_ok,t220789_ok,t220790_ok]
  decide +kernel
def t208798 : CertTree := (.branch false t220786 [(2,t220787)])
theorem t208798_ok : checkTreeNode 11 72 14 [1,3,0,10,2,7,8,13,5,6] [] [] t208798 = true := by
  dsimp only [t208798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220786_ok,t220787_ok]
  decide +kernel
def t208797 : CertTree := (.conflictDup 0 3 4 7)
theorem t208797_ok : checkTreeNode 11 72 14 [1,3,13,10,2,7,8,0,5,6] [] [] t208797 = true := by
  decide +kernel
def t208796 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208796_ok : checkTreeNode 11 72 14 [1,3,0,10,2,7,8,0,5,6] [13] [] t208796 = true := by
  decide +kernel
def t208795 : CertTree := (.branch false t220784 [(2,t220785)])
theorem t208795_ok : checkTreeNode 11 72 14 [1,3,0,8,2,7,12,13,5,6] [] [] t208795 = true := by
  dsimp only [t208795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220784_ok,t220785_ok]
  decide +kernel
def t208794 : CertTree := (.conflictDup 2 4 4 7)
theorem t208794_ok : checkTreeNode 11 72 14 [1,3,13,8,2,7,12,0,5,6] [] [] t208794 = true := by
  decide +kernel
def t208793 : CertTree := (.dual 1 [] [])
theorem t208793_ok : checkTreeNode 11 72 14 [1,3,0,8,2,7,12,0,5,6] [13] [] t208793 = true := by
  decide +kernel
def t208792 : CertTree := (.conflictDup 0 4 7 10)
theorem t208792_ok : checkTreeNode 11 72 14 [1,3,12,8,2,7,0,13,5,6] [] [] t208792 = true := by
  decide +kernel
def t208791 : CertTree := (.conflictDup 2 4 5 7)
theorem t208791_ok : checkTreeNode 11 72 14 [1,3,12,8,2,7,13,0,5,6] [] [] t208791 = true := by
  decide +kernel
def t208790 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t208790_ok : checkTreeNode 11 72 14 [1,3,12,8,2,7,0,0,5,6] [13] [] t208790 = true := by
  decide +kernel
def t208789 : CertTree := (.advance 4 6 t220783)
theorem t208789_ok : checkTreeNode 11 72 14 [1,3,0,7,2,12,10,8,5,6] [] [] t208789 = true := by
  dsimp only [t208789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220783_ok]
  decide +kernel
def t208788 : CertTree := (.conflictDup 5 7 7 9)
theorem t208788_ok : checkTreeNode 11 72 14 [1,3,0,7,2,10,8,13,5,6] [] [] t208788 = true := by
  decide +kernel
def t208787 : CertTree := (.conflictDup 2 4 4 7)
theorem t208787_ok : checkTreeNode 11 72 14 [1,3,13,7,2,10,8,0,5,6] [] [] t208787 = true := by
  decide +kernel
def t208786 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208786_ok : checkTreeNode 11 72 14 [1,3,0,7,2,10,8,0,5,6] [13] [] t208786 = true := by
  decide +kernel
def t208785 : CertTree := (.branch false t220781 [(2,t220782)])
theorem t208785_ok : checkTreeNode 11 72 14 [1,3,0,7,2,8,12,13,5,6] [] [] t208785 = true := by
  dsimp only [t208785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220781_ok,t220782_ok]
  decide +kernel
def t208784 : CertTree := (.conflictDup 2 4 5 7)
theorem t208784_ok : checkTreeNode 11 72 14 [1,3,13,7,2,8,12,0,5,6] [] [] t208784 = true := by
  decide +kernel
def t208783 : CertTree := (.dual 1 [] [])
theorem t208783_ok : checkTreeNode 11 72 14 [1,3,0,7,2,8,12,0,5,6] [13] [] t208783 = true := by
  decide +kernel
def t186034 : CertTree := (.branch false t208812 [(3,t208813),(5,t208814)])
theorem t186034_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,11,8,7,5] [] [] t186034 = true := by
  dsimp only [t186034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208812_ok,t208813_ok,t208814_ok]
  decide +kernel
def t186033 : CertTree := (.branch false t208809 [(3,t208810),(5,t208811)])
theorem t186033_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,8,11,7,5] [] [] t186033 = true := by
  dsimp only [t186033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208809_ok,t208810_ok,t208811_ok]
  decide +kernel
def t186032 : CertTree := (.advance 8 10 t208808)
theorem t186032_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,11,7,8,5] [] [] t186032 = true := by
  dsimp only [t186032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208808_ok]
  decide +kernel
def t186031 : CertTree := (.conflictDup 2 5 7 10)
theorem t186031_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,11,7,8,5] [] [] t186031 = true := by
  decide +kernel
def t186030 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186030_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,11,7,8,5] [12] [] t186030 = true := by
  decide +kernel
def t186029 : CertTree := (.branch false t208806 [(3,t208807)])
theorem t186029_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,8,7,11,5] [] [] t186029 = true := by
  dsimp only [t186029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208806_ok,t208807_ok]
  decide +kernel
def t186028 : CertTree := (.conflictDup 1 5 7 10)
theorem t186028_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,8,7,11,5] [] [] t186028 = true := by
  decide +kernel
def t186027 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186027_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,8,7,11,5] [12] [] t186027 = true := by
  decide +kernel
def t186026 : CertTree := (.conflictDup 5 7 7 9)
theorem t186026_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,8,7,12,5] [] [] t186026 = true := by
  decide +kernel
def t186025 : CertTree := (.conflictDup 1 4 4 7)
theorem t186025_ok : checkTreeNode 11 72 13 [1,3,6,12,2,11,8,7,0,5] [] [] t186025 = true := by
  decide +kernel
def t186024 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186024_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,8,7,0,5] [12] [] t186024 = true := by
  decide +kernel
def t186023 : CertTree := (.conflictDup 5 7 7 9)
theorem t186023_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,7,11,8,5] [] [] t186023 = true := by
  decide +kernel
def t186022 : CertTree := (.conflictDup 0 5 7 10)
theorem t186022_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,7,11,8,5] [] [] t186022 = true := by
  decide +kernel
def t186021 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186021_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,7,11,8,5] [12] [] t186021 = true := by
  decide +kernel
def t186020 : CertTree := (.conflictDup 5 7 7 9)
theorem t186020_ok : checkTreeNode 11 72 13 [1,3,6,0,2,12,7,8,11,5] [] [] t186020 = true := by
  decide +kernel
def t186019 : CertTree := (.conflictDup 0 5 7 10)
theorem t186019_ok : checkTreeNode 11 72 13 [1,3,6,12,2,0,7,8,11,5] [] [] t186019 = true := by
  decide +kernel
def t186018 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186018_ok : checkTreeNode 11 72 13 [1,3,6,0,2,0,7,8,11,5] [12] [] t186018 = true := by
  decide +kernel
def t186017 : CertTree := (.conflictDup 4 7 7 9)
theorem t186017_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,7,8,12,5] [] [] t186017 = true := by
  decide +kernel
def t186016 : CertTree := (.conflictDup 2 4 5 7)
theorem t186016_ok : checkTreeNode 11 72 13 [1,3,6,12,2,11,7,8,0,5] [] [] t186016 = true := by
  decide +kernel
def t186015 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186015_ok : checkTreeNode 11 72 13 [1,3,6,0,2,11,7,8,0,5] [12] [] t186015 = true := by
  decide +kernel
def t186014 : CertTree := (.branch false t208803 [(2,t208804),(3,t208805)])
theorem t186014_ok : checkTreeNode 11 72 13 [1,3,0,0,2,8,9,7,5,6] [] [] t186014 = true := by
  dsimp only [t186014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208803_ok,t208804_ok,t208805_ok]
  decide +kernel
def t186013 : CertTree := (.branch false t208800 [(2,t208801),(5,t208802)])
theorem t186013_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,9,7,5,6] [] [] t186013 = true := by
  dsimp only [t186013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208800_ok,t208801_ok,t208802_ok]
  decide +kernel
def t186012 : CertTree := (.conflictDup 3 5 7 9)
theorem t186012_ok : checkTreeNode 11 72 13 [1,3,0,12,2,8,7,9,5,6] [] [] t186012 = true := by
  decide +kernel
def t186011 : CertTree := (.conflictDup 0 3 6 8)
theorem t186011_ok : checkTreeNode 11 72 13 [1,3,12,0,2,8,7,9,5,6] [] [] t186011 = true := by
  decide +kernel
def t186010 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t186010_ok : checkTreeNode 11 72 13 [1,3,0,0,2,8,7,9,5,6] [12] [] t186010 = true := by
  decide +kernel
def t186009 : CertTree := (.advance 0 3 t208799)
theorem t186009_ok : checkTreeNode 11 72 13 [1,3,9,0,2,8,7,0,5,6] [] [] t186009 = true := by
  dsimp only [t186009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208799_ok]
  decide +kernel
def t186008 : CertTree := (.conflictDup 4 6 7 9)
theorem t186008_ok : checkTreeNode 11 72 13 [1,3,0,8,2,12,7,9,5,6] [] [] t186008 = true := by
  decide +kernel
def t186007 : CertTree := (.conflictDup 2 4 7 10)
theorem t186007_ok : checkTreeNode 11 72 13 [1,3,12,8,2,0,7,9,5,6] [] [] t186007 = true := by
  decide +kernel
def t186006 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t186006_ok : checkTreeNode 11 72 13 [1,3,0,8,2,0,7,9,5,6] [12] [] t186006 = true := by
  decide +kernel
def t186005 : CertTree := (.branch false t208796 [(2,t208797),(7,t208798)])
theorem t186005_ok : checkTreeNode 11 72 13 [1,3,0,10,2,7,8,0,5,6] [] [] t186005 = true := by
  dsimp only [t186005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208796_ok,t208797_ok,t208798_ok]
  decide +kernel
def t186004 : CertTree := (.conflictDup 4 7 7 9)
theorem t186004_ok : checkTreeNode 11 72 13 [1,3,10,0,2,7,8,12,5,6] [] [] t186004 = true := by
  decide +kernel
def t186003 : CertTree := (.conflictDup 0 3 3 5)
theorem t186003_ok : checkTreeNode 11 72 13 [1,3,10,12,2,7,8,0,5,6] [] [] t186003 = true := by
  decide +kernel
def t186002 : CertTree := (.dual 5 [(1,p 0x54841c3108),(1,p 0x84202908)] [])
theorem t186002_ok : checkTreeNode 11 72 13 [1,3,10,0,2,7,8,0,5,6] [12] [] t186002 = true := by
  decide +kernel
def t186001 : CertTree := (.conflictDup 3 6 7 9)
theorem t186001_ok : checkTreeNode 11 72 13 [1,3,0,8,2,7,0,12,5,6] [] [] t186001 = true := by
  decide +kernel
def t186000 : CertTree := (.branch false t208793 [(2,t208794),(7,t208795)])
theorem t186000_ok : checkTreeNode 11 72 13 [1,3,0,8,2,7,12,0,5,6] [] [] t186000 = true := by
  dsimp only [t186000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208793_ok,t208794_ok,t208795_ok]
  decide +kernel
def t185999 : CertTree := (.branch false t208790 [(6,t208791),(7,t208792)])
theorem t185999_ok : checkTreeNode 11 72 13 [1,3,12,8,2,7,0,0,5,6] [] [] t185999 = true := by
  dsimp only [t185999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208790_ok,t208791_ok,t208792_ok]
  decide +kernel
def t185998 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t185998_ok : checkTreeNode 11 72 13 [1,3,0,8,2,7,0,0,5,6] [12] [] t185998 = true := by
  decide +kernel
def t185997 : CertTree := (.advance 7 9 t208789)
theorem t185997_ok : checkTreeNode 11 72 13 [1,3,0,7,2,12,10,8,5,6] [] [] t185997 = true := by
  dsimp only [t185997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208789_ok]
  decide +kernel
def t185996 : CertTree := (.conflictDup 2 4 7 10)
theorem t185996_ok : checkTreeNode 11 72 13 [1,3,12,7,2,0,10,8,5,6] [] [] t185996 = true := by
  decide +kernel
def t185995 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185995_ok : checkTreeNode 11 72 13 [1,3,0,7,2,0,10,8,5,6] [12] [] t185995 = true := by
  decide +kernel
def t185994 : CertTree := (.conflictDup 3 6 7 10)
theorem t185994_ok : checkTreeNode 11 72 13 [1,3,0,7,2,12,8,10,5,6] [] [] t185994 = true := by
  decide +kernel
def t185993 : CertTree := (.conflictDup 2 5 7 10)
theorem t185993_ok : checkTreeNode 11 72 13 [1,3,12,7,2,0,8,10,5,6] [] [] t185993 = true := by
  decide +kernel
def t185992 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185992_ok : checkTreeNode 11 72 13 [1,3,0,7,2,0,8,10,5,6] [12] [] t185992 = true := by
  decide +kernel
def t185991 : CertTree := (.branch false t208786 [(2,t208787),(7,t208788)])
theorem t185991_ok : checkTreeNode 11 72 13 [1,3,0,7,2,10,8,0,5,6] [] [] t185991 = true := by
  dsimp only [t185991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208786_ok,t208787_ok,t208788_ok]
  decide +kernel
def t185990 : CertTree := (.conflictDup 3 6 7 9)
theorem t185990_ok : checkTreeNode 11 72 13 [1,3,0,7,2,8,0,12,5,6] [] [] t185990 = true := by
  decide +kernel
def t185989 : CertTree := (.branch false t208783 [(2,t208784),(7,t208785)])
theorem t185989_ok : checkTreeNode 11 72 13 [1,3,0,7,2,8,12,0,5,6] [] [] t185989 = true := by
  dsimp only [t185989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208783_ok,t208784_ok,t208785_ok]
  decide +kernel
def t185988 : CertTree := (.dual 10000 [(294,p 0x1554739839ca),(1471,p 0x1544739839ca),(588,p 0xa9e39cc),(294,p 0x2639ce),(882,p 0x39ce)] [])
theorem t185988_ok : checkTreeNode 11 72 13 [1,3,12,7,2,8,0,0,5,6] [] [] t185988 = true := by
  decide +kernel
def t185987 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t185987_ok : checkTreeNode 11 72 13 [1,3,0,7,2,8,0,0,5,6] [12] [] t185987 = true := by
  decide +kernel
def t154572 : CertTree := (.advance 8 10 t186034)
theorem t154572_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,11,8,7,5] [] [] t154572 = true := by
  dsimp only [t154572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186034_ok]
  decide +kernel
def t154571 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t154571_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,0,8,7,5] [] [] t154571 = true := by
  decide +kernel
def t154570 : CertTree := (.conflictDup 1 4 7 10)
theorem t154570_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,0,8,7,5] [] [] t154570 = true := by
  decide +kernel
def t154569 : CertTree := (.dual 16 [(1,p 0x154c931468c41852082902),(2,p 0x133463142908),(1,p 0x3463142908)] [])
theorem t154569_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,0,8,7,5] [11] [] t154569 = true := by
  decide +kernel
def t154568 : CertTree := (.advance 8 10 t186033)
theorem t154568_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,8,11,7,5] [] [] t154568 = true := by
  dsimp only [t154568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186033_ok]
  decide +kernel
def t154567 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t154567_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,8,0,7,5] [] [] t154567 = true := by
  decide +kernel
def t154566 : CertTree := (.dual 5 [(1,p 0x1525071e398a),(1,p 0x318c)] [])
theorem t154566_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,8,0,7,5] [] [] t154566 = true := by
  decide +kernel
def t154565 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t154565_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,8,0,7,5] [11] [] t154565 = true := by
  decide +kernel
def t154564 : CertTree := (.branch false t186030 [(3,t186031),(5,t186032)])
theorem t154564_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,11,7,8,5] [] [] t154564 = true := by
  dsimp only [t154564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186030_ok,t186031_ok,t186032_ok]
  decide +kernel
def t154563 : CertTree := (.conflictDup 4 6 8 10)
theorem t154563_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,0,7,8,5] [] [] t154563 = true := by
  decide +kernel
def t154562 : CertTree := (.conflictDup 3 5 8 10)
theorem t154562_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,0,7,8,5] [] [] t154562 = true := by
  decide +kernel
def t154561 : CertTree := (.dual 16 [(1,p 0x154c931468c41852082902),(2,p 0x133463142908),(1,p 0x3463142908)] [])
theorem t154561_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,0,7,8,5] [11] [] t154561 = true := by
  decide +kernel
def t154560 : CertTree := (.branch false t186027 [(3,t186028),(5,t186029)])
theorem t154560_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,8,7,11,5] [] [] t154560 = true := by
  dsimp only [t154560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186027_ok,t186028_ok,t186029_ok]
  decide +kernel
def t154559 : CertTree := (.branch false t186024 [(3,t186025),(8,t186026)])
theorem t154559_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,8,7,0,5] [] [] t154559 = true := by
  dsimp only [t154559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186024_ok,t186025_ok,t186026_ok]
  decide +kernel
def t154558 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t154558_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,8,7,0,5] [] [] t154558 = true := by
  decide +kernel
def t154557 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154557_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,8,7,0,5] [11] [] t154557 = true := by
  decide +kernel
def t154556 : CertTree := (.branch false t186021 [(3,t186022),(5,t186023)])
theorem t154556_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,7,11,8,5] [] [] t154556 = true := by
  dsimp only [t154556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186021_ok,t186022_ok,t186023_ok]
  decide +kernel
def t154555 : CertTree := (.conflictDup 4 6 8 10)
theorem t154555_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,7,0,8,5] [] [] t154555 = true := by
  decide +kernel
def t154554 : CertTree := (.conflictDup 3 5 8 10)
theorem t154554_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,7,0,8,5] [] [] t154554 = true := by
  decide +kernel
def t154553 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t154553_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,7,0,8,5] [11] [] t154553 = true := by
  decide +kernel
def t154552 : CertTree := (.branch false t186018 [(3,t186019),(5,t186020)])
theorem t154552_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,7,8,11,5] [] [] t154552 = true := by
  dsimp only [t154552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186018_ok,t186019_ok,t186020_ok]
  decide +kernel
def t154551 : CertTree := (.branch false t186015 [(3,t186016),(8,t186017)])
theorem t154551_ok : checkTreeNode 11 72 12 [1,3,6,0,2,11,7,8,0,5] [] [] t154551 = true := by
  dsimp only [t154551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186015_ok,t186016_ok,t186017_ok]
  decide +kernel
def t154550 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a)] [])
theorem t154550_ok : checkTreeNode 11 72 12 [1,3,6,11,2,0,7,8,0,5] [] [] t154550 = true := by
  decide +kernel
def t154549 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154549_ok : checkTreeNode 11 72 12 [1,3,6,0,2,0,7,8,0,5] [11] [] t154549 = true := by
  decide +kernel
def t154548 : CertTree := (.advance 7 9 t186014)
theorem t154548_ok : checkTreeNode 11 72 12 [1,3,0,0,2,8,9,7,5,6] [] [] t154548 = true := by
  dsimp only [t154548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186014_ok]
  decide +kernel
def t154547 : CertTree := (.advance 7 9 t186013)
theorem t154547_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,9,7,5,6] [] [] t154547 = true := by
  dsimp only [t154547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186013_ok]
  decide +kernel
def t154546 : CertTree := (.branch false t186010 [(2,t186011),(3,t186012)])
theorem t154546_ok : checkTreeNode 11 72 12 [1,3,0,0,2,8,7,9,5,6] [] [] t154546 = true := by
  dsimp only [t154546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186010_ok,t186011_ok,t186012_ok]
  decide +kernel
def t154545 : CertTree := (.advance 1 3 t186009)
theorem t154545_ok : checkTreeNode 11 72 12 [1,3,9,0,2,8,7,0,5,6] [] [] t154545 = true := by
  dsimp only [t154545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186009_ok]
  decide +kernel
def t154544 : CertTree := (.branch false t186006 [(2,t186007),(5,t186008)])
theorem t154544_ok : checkTreeNode 11 72 12 [1,3,0,8,2,0,7,9,5,6] [] [] t154544 = true := by
  dsimp only [t154544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186006_ok,t186007_ok,t186008_ok]
  decide +kernel
def t154543 : CertTree := (.advance 3 5 t186005)
theorem t154543_ok : checkTreeNode 11 72 12 [1,3,0,10,2,7,8,0,5,6] [] [] t154543 = true := by
  dsimp only [t154543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186005_ok]
  decide +kernel
def t154542 : CertTree := (.branch false t186002 [(3,t186003),(7,t186004)])
theorem t154542_ok : checkTreeNode 11 72 12 [1,3,10,0,2,7,8,0,5,6] [] [] t154542 = true := by
  dsimp only [t154542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186002_ok,t186003_ok,t186004_ok]
  decide +kernel
def t154541 : CertTree := (.branch false t185998 [(2,t185999),(6,t186000),(7,t186001)])
theorem t154541_ok : checkTreeNode 11 72 12 [1,3,0,8,2,7,0,0,5,6] [] [] t154541 = true := by
  dsimp only [t154541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185998_ok,t185999_ok,t186000_ok,t186001_ok]
  decide +kernel
def t154540 : CertTree := (.branch false t185995 [(2,t185996),(5,t185997)])
theorem t154540_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,10,8,5,6] [] [] t154540 = true := by
  dsimp only [t154540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185995_ok,t185996_ok,t185997_ok]
  decide +kernel
def t154539 : CertTree := (.branch false t185992 [(2,t185993),(5,t185994)])
theorem t154539_ok : checkTreeNode 11 72 12 [1,3,0,7,2,0,8,10,5,6] [] [] t154539 = true := by
  dsimp only [t154539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185992_ok,t185993_ok,t185994_ok]
  decide +kernel
def t154538 : CertTree := (.advance 4 6 t185991)
theorem t154538_ok : checkTreeNode 11 72 12 [1,3,0,7,2,10,8,0,5,6] [] [] t154538 = true := by
  dsimp only [t154538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185991_ok]
  decide +kernel
def t154537 : CertTree := (.branch false t185987 [(2,t185988),(6,t185989),(7,t185990)])
theorem t154537_ok : checkTreeNode 11 72 12 [1,3,0,7,2,8,0,0,5,6] [] [] t154537 = true := by
  dsimp only [t154537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185987_ok,t185988_ok,t185989_ok,t185990_ok]
  decide +kernel
def t116933 : CertTree := (.branch false t154569 [(3,t154570),(5,t154571),(6,t154572)])
theorem t116933_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,0,8,7,5] [] [] t116933 = true := by
  dsimp only [t116933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154569_ok,t154570_ok,t154571_ok,t154572_ok]
  decide +kernel
def t116932 : CertTree := (.branch false t154565 [(3,t154566),(5,t154567),(7,t154568)])
theorem t116932_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,8,0,7,5] [] [] t116932 = true := by
  dsimp only [t116932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154565_ok,t154566_ok,t154567_ok,t154568_ok]
  decide +kernel
def t116931 : CertTree := (.branch false t154561 [(3,t154562),(5,t154563),(6,t154564)])
theorem t116931_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,0,7,8,5] [] [] t116931 = true := by
  dsimp only [t116931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154561_ok,t154562_ok,t154563_ok,t154564_ok]
  decide +kernel
def t116930 : CertTree := (.branch false t154557 [(3,t154558),(5,t154559),(8,t154560)])
theorem t116930_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,8,7,0,5] [] [] t116930 = true := by
  dsimp only [t116930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154557_ok,t154558_ok,t154559_ok,t154560_ok]
  decide +kernel
def t116929 : CertTree := (.branch false t154553 [(3,t154554),(5,t154555),(7,t154556)])
theorem t116929_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,7,0,8,5] [] [] t116929 = true := by
  dsimp only [t116929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154553_ok,t154554_ok,t154555_ok,t154556_ok]
  decide +kernel
def t116928 : CertTree := (.branch false t154549 [(3,t154550),(5,t154551),(8,t154552)])
theorem t116928_ok : checkTreeNode 11 72 11 [1,3,6,0,2,0,7,8,0,5] [] [] t116928 = true := by
  dsimp only [t116928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154549_ok,t154550_ok,t154551_ok,t154552_ok]
  decide +kernel
def t116927 : CertTree := (.advance 8 10 t154548)
theorem t116927_ok : checkTreeNode 11 72 11 [1,3,0,0,2,8,9,7,5,6] [] [] t116927 = true := by
  dsimp only [t116927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154548_ok]
  decide +kernel
def t116926 : CertTree := (.advance 8 10 t154547)
theorem t116926_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,9,7,5,6] [] [] t116926 = true := by
  dsimp only [t116926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154547_ok]
  decide +kernel
def t116925 : CertTree := (.advance 8 10 t154546)
theorem t116925_ok : checkTreeNode 11 72 11 [1,3,0,0,2,8,7,9,5,6] [] [] t116925 = true := by
  dsimp only [t116925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154546_ok]
  decide +kernel
def t116924 : CertTree := (.advance 8 10 t154545)
theorem t116924_ok : checkTreeNode 11 72 11 [1,3,9,0,2,8,7,0,5,6] [] [] t116924 = true := by
  dsimp only [t116924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154545_ok]
  decide +kernel
def t116923 : CertTree := (.advance 8 10 t154544)
theorem t116923_ok : checkTreeNode 11 72 11 [1,3,0,8,2,0,7,9,5,6] [] [] t116923 = true := by
  dsimp only [t116923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154544_ok]
  decide +kernel
def t116922 : CertTree := (.conflictDup 4 7 7 10)
theorem t116922_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,10,8,5,6] [] [] t116922 = true := by
  decide +kernel
def t116921 : CertTree := (.conflictDup 3 6 7 10)
theorem t116921_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,0,8,5,6] [] [] t116921 = true := by
  decide +kernel
def t116920 : CertTree := (.conflictDup 1 3 7 9)
theorem t116920_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,0,8,5,6] [] [] t116920 = true := by
  decide +kernel
def t116919 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t116919_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,0,8,5,6] [10] [] t116919 = true := by
  decide +kernel
def t116918 : CertTree := (.conflictDup 5 7 7 9)
theorem t116918_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,10,5,6] [] [] t116918 = true := by
  decide +kernel
def t116917 : CertTree := (.advance 8 10 t154543)
theorem t116917_ok : checkTreeNode 11 72 11 [1,3,0,10,2,7,8,0,5,6] [] [] t116917 = true := by
  dsimp only [t116917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154543_ok]
  decide +kernel
def t116916 : CertTree := (.advance 8 10 t154542)
theorem t116916_ok : checkTreeNode 11 72 11 [1,3,10,0,2,7,8,0,5,6] [] [] t116916 = true := by
  dsimp only [t116916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154542_ok]
  decide +kernel
def t116915 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t116915_ok : checkTreeNode 11 72 11 [1,3,0,0,2,7,8,0,5,6] [10] [] t116915 = true := by
  decide +kernel
def t116914 : CertTree := (.advance 8 10 t154541)
theorem t116914_ok : checkTreeNode 11 72 11 [1,3,0,8,2,7,0,0,5,6] [] [] t116914 = true := by
  dsimp only [t116914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154541_ok]
  decide +kernel
def t116913 : CertTree := (.advance 8 10 t154540)
theorem t116913_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,10,8,5,6] [] [] t116913 = true := by
  dsimp only [t116913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154540_ok]
  decide +kernel
def t116912 : CertTree := (.conflictDup 3 6 7 10)
theorem t116912_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,0,8,5,6] [] [] t116912 = true := by
  decide +kernel
def t116911 : CertTree := (.conflictDup 2 5 7 10)
theorem t116911_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,0,8,5,6] [] [] t116911 = true := by
  decide +kernel
def t116910 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t116910_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,0,8,5,6] [10] [] t116910 = true := by
  decide +kernel
def t116909 : CertTree := (.advance 8 10 t154539)
theorem t116909_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,10,5,6] [] [] t116909 = true := by
  dsimp only [t116909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154539_ok]
  decide +kernel
def t116908 : CertTree := (.advance 8 10 t154538)
theorem t116908_ok : checkTreeNode 11 72 11 [1,3,0,7,2,10,8,0,5,6] [] [] t116908 = true := by
  dsimp only [t116908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154538_ok]
  decide +kernel
def t116907 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t116907_ok : checkTreeNode 11 72 11 [1,3,10,7,2,0,8,0,5,6] [] [] t116907 = true := by
  decide +kernel
def t116906 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116906_ok : checkTreeNode 11 72 11 [1,3,0,7,2,0,8,0,5,6] [10] [] t116906 = true := by
  decide +kernel
def t116905 : CertTree := (.advance 8 10 t154537)
theorem t116905_ok : checkTreeNode 11 72 11 [1,3,0,7,2,8,0,0,5,6] [] [] t116905 = true := by
  dsimp only [t116905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154537_ok]
  decide +kernel
def t78435 : CertTree := (.advance 0 3 t116933)
theorem t78435_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,0,8,7,5] [] [] t78435 = true := by
  dsimp only [t78435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116933_ok]
  decide +kernel
def t78434 : CertTree := (.advance 0 3 t116932)
theorem t78434_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,8,0,7,5] [] [] t78434 = true := by
  dsimp only [t78434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116932_ok]
  decide +kernel
def t78433 : CertTree := (.advance 0 3 t116931)
theorem t78433_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,0,7,8,5] [] [] t78433 = true := by
  dsimp only [t78433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116931_ok]
  decide +kernel
def t78432 : CertTree := (.advance 0 3 t116930)
theorem t78432_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,8,7,0,5] [] [] t78432 = true := by
  dsimp only [t78432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116930_ok]
  decide +kernel
def t78431 : CertTree := (.advance 0 3 t116929)
theorem t78431_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,7,0,8,5] [] [] t78431 = true := by
  dsimp only [t78431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116929_ok]
  decide +kernel
def t78430 : CertTree := (.advance 0 3 t116928)
theorem t78430_ok : checkTreeNode 11 72 10 [1,3,6,0,2,0,7,8,0,5] [] [] t78430 = true := by
  dsimp only [t78430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116928_ok]
  decide +kernel
def t78429 : CertTree := (.conflictDup 4 6 8 10)
theorem t78429_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,8,7,5,6] [] [] t78429 = true := by
  decide +kernel
def t78428 : CertTree := (.conflictDup 3 5 8 10)
theorem t78428_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,8,7,5,6] [] [] t78428 = true := by
  decide +kernel
def t78427 : CertTree := (.conflictDup 1 3 7 9)
theorem t78427_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,8,7,5,6] [] [] t78427 = true := by
  decide +kernel
def t78426 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78426_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,8,7,5,6] [9] [] t78426 = true := by
  decide +kernel
def t78425 : CertTree := (.advance 4 6 t116927)
theorem t78425_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,9,7,5,6] [] [] t78425 = true := by
  dsimp only [t78425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116927_ok]
  decide +kernel
def t78424 : CertTree := (.conflictDup 3 5 8 10)
theorem t78424_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,0,7,5,6] [] [] t78424 = true := by
  decide +kernel
def t78423 : CertTree := (.conflictDup 1 3 7 9)
theorem t78423_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,0,7,5,6] [] [] t78423 = true := by
  decide +kernel
def t78422 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t78422_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,0,7,5,6] [9] [] t78422 = true := by
  decide +kernel
def t78421 : CertTree := (.advance 3 5 t116926)
theorem t78421_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,9,7,5,6] [] [] t78421 = true := by
  dsimp only [t78421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116926_ok]
  decide +kernel
def t78420 : CertTree := (.conflictDup 4 6 8 10)
theorem t78420_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,0,7,5,6] [] [] t78420 = true := by
  decide +kernel
def t78419 : CertTree := (.conflictDup 1 3 7 9)
theorem t78419_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,0,7,5,6] [] [] t78419 = true := by
  decide +kernel
def t78418 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t78418_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,0,7,5,6] [9] [] t78418 = true := by
  decide +kernel
def t78417 : CertTree := (.conflictDup 4 6 8 10)
theorem t78417_ok : checkTreeNode 11 72 10 [1,3,0,0,2,9,7,8,5,6] [] [] t78417 = true := by
  decide +kernel
def t78416 : CertTree := (.conflictDup 3 5 8 10)
theorem t78416_ok : checkTreeNode 11 72 10 [1,3,0,9,2,0,7,8,5,6] [] [] t78416 = true := by
  decide +kernel
def t78415 : CertTree := (.conflictDup 0 3 7 9)
theorem t78415_ok : checkTreeNode 11 72 10 [1,3,9,0,2,0,7,8,5,6] [] [] t78415 = true := by
  decide +kernel
def t78414 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t78414_ok : checkTreeNode 11 72 10 [1,3,0,0,2,0,7,8,5,6] [9] [] t78414 = true := by
  decide +kernel
def t78413 : CertTree := (.advance 4 6 t116925)
theorem t78413_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,9,5,6] [] [] t78413 = true := by
  dsimp only [t78413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116925_ok]
  decide +kernel
def t78412 : CertTree := (.conflictDup 3 5 8 10)
theorem t78412_ok : checkTreeNode 11 72 10 [1,3,0,9,2,8,7,0,5,6] [] [] t78412 = true := by
  decide +kernel
def t78411 : CertTree := (.advance 4 6 t116924)
theorem t78411_ok : checkTreeNode 11 72 10 [1,3,9,0,2,8,7,0,5,6] [] [] t78411 = true := by
  dsimp only [t78411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116924_ok]
  decide +kernel
def t78410 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t78410_ok : checkTreeNode 11 72 10 [1,3,0,0,2,8,7,0,5,6] [9] [] t78410 = true := by
  decide +kernel
def t78409 : CertTree := (.advance 3 5 t116923)
theorem t78409_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,9,5,6] [] [] t78409 = true := by
  dsimp only [t78409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116923_ok]
  decide +kernel
def t78408 : CertTree := (.conflictDup 4 6 8 10)
theorem t78408_ok : checkTreeNode 11 72 10 [1,3,0,8,2,9,7,0,5,6] [] [] t78408 = true := by
  decide +kernel
def t78407 : CertTree := (.dual 10002 [(833,p 0x54a41c78e62873103186),(834,p 0x2a520e3c73143188)] [])
theorem t78407_ok : checkTreeNode 11 72 10 [1,3,9,8,2,0,7,0,5,6] [] [] t78407 = true := by
  decide +kernel
def t78406 : CertTree := (.dual 9 [(1,p 0x2a4a0e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t78406_ok : checkTreeNode 11 72 10 [1,3,0,8,2,0,7,0,5,6] [9] [] t78406 = true := by
  decide +kernel
def t78405 : CertTree := (.branch false t116919 [(2,t116920),(3,t116921),(6,t116922)])
theorem t78405_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,0,8,5,6] [] [] t78405 = true := by
  dsimp only [t78405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116919_ok,t116920_ok,t116921_ok,t116922_ok]
  decide +kernel
def t78404 : CertTree := (.branch false t116915 [(2,t116916),(3,t116917),(7,t116918)])
theorem t78404_ok : checkTreeNode 11 72 10 [1,3,0,0,2,7,8,0,5,6] [] [] t78404 = true := by
  dsimp only [t78404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116915_ok,t116916_ok,t116917_ok,t116918_ok]
  decide +kernel
def t78403 : CertTree := (.advance 3 5 t116914)
theorem t78403_ok : checkTreeNode 11 72 10 [1,3,0,8,2,7,0,0,5,6] [] [] t78403 = true := by
  dsimp only [t78403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116914_ok]
  decide +kernel
def t78402 : CertTree := (.branch false t116910 [(2,t116911),(5,t116912),(6,t116913)])
theorem t78402_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,0,8,5,6] [] [] t78402 = true := by
  dsimp only [t78402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116910_ok,t116911_ok,t116912_ok,t116913_ok]
  decide +kernel
def t78401 : CertTree := (.branch false t116906 [(2,t116907),(5,t116908),(7,t116909)])
theorem t78401_ok : checkTreeNode 11 72 10 [1,3,0,7,2,0,8,0,5,6] [] [] t78401 = true := by
  dsimp only [t78401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116906_ok,t116907_ok,t116908_ok,t116909_ok]
  decide +kernel
def t78400 : CertTree := (.advance 4 6 t116905)
theorem t78400_ok : checkTreeNode 11 72 10 [1,3,0,7,2,8,0,0,5,6] [] [] t78400 = true := by
  dsimp only [t78400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116905_ok]
  decide +kernel
def t45053 : CertTree := (.advance 1 3 t78435)
theorem t45053_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,8,7,5] [] [] t45053 = true := by
  dsimp only [t45053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78435_ok]
  decide +kernel
def t45052 : CertTree := (.advance 1 3 t78434)
theorem t45052_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,8,0,7,5] [] [] t45052 = true := by
  dsimp only [t45052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78434_ok]
  decide +kernel
def t45051 : CertTree := (.conflictDup 0 3 4 6)
theorem t45051_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,0,0,7,5] [] [] t45051 = true := by
  decide +kernel
def t45050 : CertTree := (.conflictDup 0 3 3 5)
theorem t45050_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,0,0,7,5] [] [] t45050 = true := by
  decide +kernel
def t45049 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t45049_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,0,7,5] [8] [] t45049 = true := by
  decide +kernel
def t45048 : CertTree := (.advance 1 3 t78433)
theorem t45048_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,7,8,5] [] [] t45048 = true := by
  dsimp only [t45048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78433_ok]
  decide +kernel
def t45047 : CertTree := (.advance 1 3 t78432)
theorem t45047_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,8,7,0,5] [] [] t45047 = true := by
  dsimp only [t45047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78432_ok]
  decide +kernel
def t45046 : CertTree := (.conflictDup 0 3 4 6)
theorem t45046_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,0,7,0,5] [] [] t45046 = true := by
  decide +kernel
def t45045 : CertTree := (.conflictDup 0 3 3 5)
theorem t45045_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,0,7,0,5] [] [] t45045 = true := by
  decide +kernel
def t45044 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t45044_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,0,7,0,5] [8] [] t45044 = true := by
  decide +kernel
def t45043 : CertTree := (.advance 1 3 t78431)
theorem t45043_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,7,0,8,5] [] [] t45043 = true := by
  dsimp only [t45043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78431_ok]
  decide +kernel
def t45042 : CertTree := (.advance 1 3 t78430)
theorem t45042_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,7,8,0,5] [] [] t45042 = true := by
  dsimp only [t45042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78430_ok]
  decide +kernel
def t45041 : CertTree := (.conflictDup 0 3 4 6)
theorem t45041_ok : checkTreeNode 11 72 9 [1,3,6,0,2,8,7,0,0,5] [] [] t45041 = true := by
  decide +kernel
def t45040 : CertTree := (.conflictDup 0 3 3 5)
theorem t45040_ok : checkTreeNode 11 72 9 [1,3,6,8,2,0,7,0,0,5] [] [] t45040 = true := by
  decide +kernel
def t45039 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45039_ok : checkTreeNode 11 72 9 [1,3,6,0,2,0,7,0,0,5] [8] [] t45039 = true := by
  decide +kernel
def t45038 : CertTree := (.branch false t78426 [(2,t78427),(3,t78428),(5,t78429)])
theorem t45038_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,8,7,5,6] [] [] t45038 = true := by
  dsimp only [t45038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78426_ok,t78427_ok,t78428_ok,t78429_ok]
  decide +kernel
def t45037 : CertTree := (.branch false t78422 [(2,t78423),(3,t78424),(6,t78425)])
theorem t45037_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,0,7,5,6] [] [] t45037 = true := by
  dsimp only [t45037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78422_ok,t78423_ok,t78424_ok,t78425_ok]
  decide +kernel
def t45036 : CertTree := (.branch false t78418 [(2,t78419),(5,t78420),(6,t78421)])
theorem t45036_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,0,7,5,6] [] [] t45036 = true := by
  dsimp only [t45036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78418_ok,t78419_ok,t78420_ok,t78421_ok]
  decide +kernel
def t45035 : CertTree := (.conflictDup 1 3 8 10)
theorem t45035_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,0,7,5,6] [] [] t45035 = true := by
  decide +kernel
def t45034 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t45034_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,0,7,5,6] [8] [] t45034 = true := by
  decide +kernel
def t45033 : CertTree := (.branch false t78414 [(2,t78415),(3,t78416),(5,t78417)])
theorem t45033_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,8,5,6] [] [] t45033 = true := by
  dsimp only [t45033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78414_ok,t78415_ok,t78416_ok,t78417_ok]
  decide +kernel
def t45032 : CertTree := (.branch false t78410 [(2,t78411),(3,t78412),(7,t78413)])
theorem t45032_ok : checkTreeNode 11 72 9 [1,3,0,0,2,8,7,0,5,6] [] [] t45032 = true := by
  dsimp only [t45032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78410_ok,t78411_ok,t78412_ok,t78413_ok]
  decide +kernel
def t45031 : CertTree := (.branch false t78406 [(2,t78407),(5,t78408),(7,t78409)])
theorem t45031_ok : checkTreeNode 11 72 9 [1,3,0,8,2,0,7,0,5,6] [] [] t45031 = true := by
  dsimp only [t45031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78406_ok,t78407_ok,t78408_ok,t78409_ok]
  decide +kernel
def t45030 : CertTree := (.conflictDup 1 3 8 10)
theorem t45030_ok : checkTreeNode 11 72 9 [1,3,8,0,2,0,7,0,5,6] [] [] t45030 = true := by
  decide +kernel
def t45029 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45029_ok : checkTreeNode 11 72 9 [1,3,0,0,2,0,7,0,5,6] [8] [] t45029 = true := by
  decide +kernel
def t45028 : CertTree := (.advance 4 6 t78405)
theorem t45028_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,8,5,6] [] [] t45028 = true := by
  dsimp only [t45028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78405_ok]
  decide +kernel
def t45027 : CertTree := (.advance 4 6 t78404)
theorem t45027_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,8,0,5,6] [] [] t45027 = true := by
  dsimp only [t45027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78404_ok]
  decide +kernel
def t45026 : CertTree := (.advance 4 6 t78403)
theorem t45026_ok : checkTreeNode 11 72 9 [1,3,0,8,2,7,0,0,5,6] [] [] t45026 = true := by
  dsimp only [t45026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78403_ok]
  decide +kernel
def t45025 : CertTree := (.conflictDup 1 3 8 10)
theorem t45025_ok : checkTreeNode 11 72 9 [1,3,8,0,2,7,0,0,5,6] [] [] t45025 = true := by
  decide +kernel
def t45024 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t45024_ok : checkTreeNode 11 72 9 [1,3,0,0,2,7,0,0,5,6] [8] [] t45024 = true := by
  decide +kernel
def t45023 : CertTree := (.advance 3 5 t78402)
theorem t45023_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,8,5,6] [] [] t45023 = true := by
  dsimp only [t45023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78402_ok]
  decide +kernel
def t45022 : CertTree := (.advance 3 5 t78401)
theorem t45022_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,8,0,5,6] [] [] t45022 = true := by
  dsimp only [t45022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78401_ok]
  decide +kernel
def t45021 : CertTree := (.advance 3 5 t78400)
theorem t45021_ok : checkTreeNode 11 72 9 [1,3,0,7,2,8,0,0,5,6] [] [] t45021 = true := by
  dsimp only [t45021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78400_ok]
  decide +kernel
def t45020 : CertTree := (.conflictDup 1 3 8 10)
theorem t45020_ok : checkTreeNode 11 72 9 [1,3,8,7,2,0,0,0,5,6] [] [] t45020 = true := by
  decide +kernel
def t45019 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45019_ok : checkTreeNode 11 72 9 [1,3,0,7,2,0,0,0,5,6] [8] [] t45019 = true := by
  decide +kernel
def t22107 : CertTree := (.branch false t45049 [(3,t45050),(5,t45051),(6,t45052),(7,t45053)])
theorem t22107_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,0,7,5] [] [] t22107 = true := by
  dsimp only [t22107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45049_ok,t45050_ok,t45051_ok,t45052_ok,t45053_ok]
  decide +kernel
def t22106 : CertTree := (.branch false t45044 [(3,t45045),(5,t45046),(6,t45047),(8,t45048)])
theorem t22106_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,7,0,5] [] [] t22106 = true := by
  dsimp only [t22106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45044_ok,t45045_ok,t45046_ok,t45047_ok,t45048_ok]
  decide +kernel
def t22105 : CertTree := (.branch false t45039 [(3,t45040),(5,t45041),(7,t45042),(8,t45043)])
theorem t22105_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,7,0,0,5] [] [] t22105 = true := by
  dsimp only [t22105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45039_ok,t45040_ok,t45041_ok,t45042_ok,t45043_ok]
  decide +kernel
def t22104 : CertTree := (.conflictDup 1 3 4 6)
theorem t22104_ok : checkTreeNode 11 72 8 [1,3,6,0,2,7,0,0,0,5] [] [] t22104 = true := by
  decide +kernel
def t22103 : CertTree := (.conflictDup 1 3 3 5)
theorem t22103_ok : checkTreeNode 11 72 8 [1,3,6,7,2,0,0,0,0,5] [] [] t22103 = true := by
  decide +kernel
def t22102 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t22102_ok : checkTreeNode 11 72 8 [1,3,6,0,2,0,0,0,0,5] [7] [] t22102 = true := by
  decide +kernel
def t22101 : CertTree := (.branch false t45034 [(2,t45035),(3,t45036),(5,t45037),(6,t45038)])
theorem t22101_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,7,5,6] [] [] t22101 = true := by
  dsimp only [t22101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45034_ok,t45035_ok,t45036_ok,t45037_ok,t45038_ok]
  decide +kernel
def t22100 : CertTree := (.branch false t45029 [(2,t45030),(3,t45031),(5,t45032),(7,t45033)])
theorem t22100_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,7,0,5,6] [] [] t22100 = true := by
  dsimp only [t22100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45029_ok,t45030_ok,t45031_ok,t45032_ok,t45033_ok]
  decide +kernel
def t22099 : CertTree := (.branch false t45024 [(2,t45025),(3,t45026),(6,t45027),(7,t45028)])
theorem t22099_ok : checkTreeNode 11 72 8 [1,3,0,0,2,7,0,0,5,6] [] [] t22099 = true := by
  dsimp only [t22099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45024_ok,t45025_ok,t45026_ok,t45027_ok,t45028_ok]
  decide +kernel
def t22098 : CertTree := (.branch false t45019 [(2,t45020),(5,t45021),(6,t45022),(7,t45023)])
theorem t22098_ok : checkTreeNode 11 72 8 [1,3,0,7,2,0,0,0,5,6] [] [] t22098 = true := by
  dsimp only [t22098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45019_ok,t45020_ok,t45021_ok,t45022_ok,t45023_ok]
  decide +kernel
def t22097 : CertTree := (.conflictDup 0 3 8 10)
theorem t22097_ok : checkTreeNode 11 72 8 [1,3,7,0,2,0,0,0,5,6] [] [] t22097 = true := by
  decide +kernel
def t22096 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22096_ok : checkTreeNode 11 72 8 [1,3,0,0,2,0,0,0,5,6] [7] [] t22096 = true := by
  decide +kernel
def t8394 : CertTree := (.branch false t22102 [(3,t22103),(5,t22104),(6,t22105),(7,t22106),(8,t22107)])
theorem t8394_ok : checkTreeNode 11 72 7 [1,3,6,0,2,0,0,0,0,5] [] [] t8394 = true := by
  dsimp only [t8394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22102_ok,t22103_ok,t22104_ok,t22105_ok,t22106_ok,t22107_ok]
  decide +kernel
def t8393 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t8393_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,0,0,5] [6] [] t8393 = true := by
  decide +kernel
def t8392 : CertTree := (.branch false t22096 [(2,t22097),(3,t22098),(5,t22099),(6,t22100),(7,t22101)])
theorem t8392_ok : checkTreeNode 11 72 7 [1,3,0,0,2,0,0,0,5,6] [] [] t8392 = true := by
  dsimp only [t8392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22096_ok,t22097_ok,t22098_ok,t22099_ok,t22100_ok,t22101_ok]
  decide +kernel
end Pure11L72
