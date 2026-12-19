import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207912 : CertTree := (.conflictDup 5 7 8 11)
theorem t207912_ok : checkTreeNode 12 85 15 [3,5,0,12,1,9,11,7,14,2,4] [] [] t207912 = true := by
  decide +kernel
def t207911 : CertTree := (.conflictDup 2 5 5 8)
theorem t207911_ok : checkTreeNode 12 85 15 [3,5,14,12,1,9,11,7,0,2,4] [] [] t207911 = true := by
  decide +kernel
def t207910 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207910_ok : checkTreeNode 12 85 15 [3,5,0,12,1,9,11,7,0,2,4] [14] [] t207910 = true := by
  decide +kernel
def t201264 : CertTree := (.conflictDup 1 3 8 10)
theorem t201264_ok : checkTreeNode 12 85 14 [3,5,10,0,1,11,9,7,13,2,4] [] [] t201264 = true := by
  decide +kernel
def t201263 : CertTree := (.conflictDup 1 4 4 8)
theorem t201263_ok : checkTreeNode 12 85 14 [3,5,10,13,1,11,9,7,0,2,4] [] [] t201263 = true := by
  decide +kernel
def t201262 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201262_ok : checkTreeNode 12 85 14 [3,5,10,0,1,11,9,7,0,2,4] [13] [] t201262 = true := by
  decide +kernel
def t201261 : CertTree := (.branch false t207910 [(2,t207911),(8,t207912)])
theorem t201261_ok : checkTreeNode 12 85 14 [3,5,0,12,1,9,11,7,0,2,4] [] [] t201261 = true := by
  dsimp only [t201261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207910_ok,t207911_ok,t207912_ok]
  decide +kernel
def t201260 : CertTree := (.conflictDup 6 8 8 11)
theorem t201260_ok : checkTreeNode 12 85 14 [3,5,9,0,1,10,12,7,13,2,4] [] [] t201260 = true := by
  decide +kernel
def t201259 : CertTree := (.conflictDup 2 4 5 7)
theorem t201259_ok : checkTreeNode 12 85 14 [3,5,9,13,1,10,12,7,0,2,4] [] [] t201259 = true := by
  decide +kernel
def t201258 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201258_ok : checkTreeNode 12 85 14 [3,5,9,0,1,10,12,7,0,2,4] [13] [] t201258 = true := by
  decide +kernel
def t185818 : CertTree := (.conflictDup 5 7 7 9)
theorem t185818_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,9,7,12,2,4] [] [] t185818 = true := by
  decide +kernel
def t185817 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t185817_ok : checkTreeNode 12 85 13 [3,5,0,12,1,10,9,7,0,2,4] [] [] t185817 = true := by
  decide +kernel
def t185816 : CertTree := (.conflictDup 0 3 4 7)
theorem t185816_ok : checkTreeNode 12 85 13 [3,5,12,0,1,10,9,7,0,2,4] [] [] t185816 = true := by
  decide +kernel
def t185815 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185815_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,9,7,0,2,4] [12] [] t185815 = true := by
  decide +kernel
def t185814 : CertTree := (.branch false t201262 [(3,t201263),(8,t201264)])
theorem t185814_ok : checkTreeNode 12 85 13 [3,5,10,0,1,11,9,7,0,2,4] [] [] t185814 = true := by
  dsimp only [t185814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201262_ok,t201263_ok,t201264_ok]
  decide +kernel
def t185813 : CertTree := (.conflictDup 6 8 8 11)
theorem t185813_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,11,7,12,2,4] [] [] t185813 = true := by
  decide +kernel
def t185812 : CertTree := (.advance 3 5 t201261)
theorem t185812_ok : checkTreeNode 12 85 13 [3,5,0,12,1,9,11,7,0,2,4] [] [] t185812 = true := by
  dsimp only [t185812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201261_ok]
  decide +kernel
def t185811 : CertTree := (.conflictDup 0 3 5 7)
theorem t185811_ok : checkTreeNode 12 85 13 [3,5,12,0,1,9,11,7,0,2,4] [] [] t185811 = true := by
  decide +kernel
def t185810 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185810_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,11,7,0,2,4] [12] [] t185810 = true := by
  decide +kernel
def t185809 : CertTree := (.conflictDup 0 3 7 9)
theorem t185809_ok : checkTreeNode 12 85 13 [3,5,11,0,1,9,0,7,12,2,4] [] [] t185809 = true := by
  decide +kernel
def t185808 : CertTree := (.conflictDup 0 3 6 8)
theorem t185808_ok : checkTreeNode 12 85 13 [3,5,11,0,1,9,12,7,0,2,4] [] [] t185808 = true := by
  decide +kernel
def t185807 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185807_ok : checkTreeNode 12 85 13 [3,5,11,12,1,9,0,7,0,2,4] [] [] t185807 = true := by
  decide +kernel
def t185806 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185806_ok : checkTreeNode 12 85 13 [3,5,11,0,1,9,0,7,0,2,4] [12] [] t185806 = true := by
  decide +kernel
def t185805 : CertTree := (.conflictDup 1 3 8 10)
theorem t185805_ok : checkTreeNode 12 85 13 [3,5,9,0,1,10,0,7,12,2,4] [] [] t185805 = true := by
  decide +kernel
def t185804 : CertTree := (.branch false t201258 [(3,t201259),(8,t201260)])
theorem t185804_ok : checkTreeNode 12 85 13 [3,5,9,0,1,10,12,7,0,2,4] [] [] t185804 = true := by
  dsimp only [t185804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201258_ok,t201259_ok,t201260_ok]
  decide +kernel
def t185803 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t185803_ok : checkTreeNode 12 85 13 [3,5,9,12,1,10,0,7,0,2,4] [] [] t185803 = true := by
  decide +kernel
def t185802 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185802_ok : checkTreeNode 12 85 13 [3,5,9,0,1,10,0,7,0,2,4] [12] [] t185802 = true := by
  decide +kernel
def t185801 : CertTree := (.conflictDup 4 7 8 11)
theorem t185801_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,7,9,12,2,4] [] [] t185801 = true := by
  decide +kernel
def t185800 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185800_ok : checkTreeNode 12 85 13 [3,5,0,12,1,10,7,9,0,2,4] [] [] t185800 = true := by
  decide +kernel
def t185799 : CertTree := (.conflictDup 1 3 5 7)
theorem t185799_ok : checkTreeNode 12 85 13 [3,5,12,0,1,10,7,9,0,2,4] [] [] t185799 = true := by
  decide +kernel
def t185798 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185798_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,7,9,0,2,4] [12] [] t185798 = true := by
  decide +kernel
def t156966 : CertTree := (.conflictDup 6 8 8 11)
theorem t156966_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,9,8,11,2,4] [] [] t156966 = true := by
  decide +kernel
def t156965 : CertTree := (.conflictDup 1 3 4 6)
theorem t156965_ok : checkTreeNode 12 85 12 [3,7,5,0,1,11,9,8,0,2,4] [] [] t156965 = true := by
  decide +kernel
def t156964 : CertTree := (.conflictDup 2 5 6 8)
theorem t156964_ok : checkTreeNode 12 85 12 [3,7,5,11,1,0,9,8,0,2,4] [] [] t156964 = true := by
  decide +kernel
def t156963 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156963_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,9,8,0,2,4] [11] [] t156963 = true := by
  decide +kernel
def t156962 : CertTree := (.conflictDup 6 8 8 11)
theorem t156962_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,8,9,11,2,4] [] [] t156962 = true := by
  decide +kernel
def t156961 : CertTree := (.conflictDup 1 3 4 6)
theorem t156961_ok : checkTreeNode 12 85 12 [3,7,5,0,1,11,8,9,0,2,4] [] [] t156961 = true := by
  decide +kernel
def t156960 : CertTree := (.conflictDup 2 5 6 8)
theorem t156960_ok : checkTreeNode 12 85 12 [3,7,5,11,1,0,8,9,0,2,4] [] [] t156960 = true := by
  decide +kernel
def t156959 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156959_ok : checkTreeNode 12 85 12 [3,7,5,0,1,0,8,9,0,2,4] [11] [] t156959 = true := by
  decide +kernel
def t156958 : CertTree := (.branch false t185815 [(2,t185816),(3,t185817),(8,t185818)])
theorem t156958_ok : checkTreeNode 12 85 12 [3,5,0,0,1,10,9,7,0,2,4] [] [] t156958 = true := by
  dsimp only [t156958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185815_ok,t185816_ok,t185817_ok,t185818_ok]
  decide +kernel
def t156957 : CertTree := (.conflictDup 0 3 7 9)
theorem t156957_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,9,7,11,2,4] [] [] t156957 = true := by
  decide +kernel
def t156956 : CertTree := (.advance 4 6 t185814)
theorem t156956_ok : checkTreeNode 12 85 12 [3,5,10,0,1,11,9,7,0,2,4] [] [] t156956 = true := by
  dsimp only [t156956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185814_ok]
  decide +kernel
def t156955 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156955_ok : checkTreeNode 12 85 12 [3,5,10,11,1,0,9,7,0,2,4] [] [] t156955 = true := by
  decide +kernel
def t156954 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156954_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,9,7,0,2,4] [11] [] t156954 = true := by
  decide +kernel
def t156953 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x10738d1c318818c2)] [])
theorem t156953_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,0,7,11,2,4] [] [] t156953 = true := by
  decide +kernel
def t156952 : CertTree := (.branch false t185810 [(2,t185811),(3,t185812),(8,t185813)])
theorem t156952_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,11,7,0,2,4] [] [] t156952 = true := by
  dsimp only [t156952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185810_ok,t185811_ok,t185812_ok,t185813_ok]
  decide +kernel
def t156951 : CertTree := (.dual 9998 [(833,p 0x5cb4a0a90730839439c834518828c2),(1667,p 0x14948739c18c6),(833,p 0x39ce)] [])
theorem t156951_ok : checkTreeNode 12 85 12 [3,5,0,11,1,9,0,7,0,2,4] [] [] t156951 = true := by
  decide +kernel
def t156950 : CertTree := (.branch false t185806 [(3,t185807),(6,t185808),(8,t185809)])
theorem t156950_ok : checkTreeNode 12 85 12 [3,5,11,0,1,9,0,7,0,2,4] [] [] t156950 = true := by
  dsimp only [t156950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185806_ok,t185807_ok,t185808_ok,t185809_ok]
  decide +kernel
def t156949 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156949_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,0,7,0,2,4] [11] [] t156949 = true := by
  decide +kernel
def t156948 : CertTree := (.branch false t185802 [(3,t185803),(6,t185804),(8,t185805)])
theorem t156948_ok : checkTreeNode 12 85 12 [3,5,9,0,1,10,0,7,0,2,4] [] [] t156948 = true := by
  dsimp only [t156948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185802_ok,t185803_ok,t185804_ok,t185805_ok]
  decide +kernel
def t156947 : CertTree := (.branch false t185798 [(2,t185799),(3,t185800),(8,t185801)])
theorem t156947_ok : checkTreeNode 12 85 12 [3,5,0,0,1,10,7,9,0,2,4] [] [] t156947 = true := by
  dsimp only [t156947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185798_ok,t185799_ok,t185800_ok,t185801_ok]
  decide +kernel
def t156946 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t156946_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,7,9,11,2,4] [] [] t156946 = true := by
  decide +kernel
def t156945 : CertTree := (.conflictDup 0 3 5 7)
theorem t156945_ok : checkTreeNode 12 85 12 [3,5,10,0,1,11,7,9,0,2,4] [] [] t156945 = true := by
  decide +kernel
def t156944 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156944_ok : checkTreeNode 12 85 12 [3,5,10,11,1,0,7,9,0,2,4] [] [] t156944 = true := by
  decide +kernel
def t156943 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156943_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,7,9,0,2,4] [11] [] t156943 = true := by
  decide +kernel
def t156942 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t156942_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,10,9,11,2,4] [] [] t156942 = true := by
  decide +kernel
def t156941 : CertTree := (.conflictDup 1 3 4 6)
theorem t156941_ok : checkTreeNode 12 85 12 [3,5,7,0,1,11,10,9,0,2,4] [] [] t156941 = true := by
  decide +kernel
def t156940 : CertTree := (.conflictDup 2 5 6 8)
theorem t156940_ok : checkTreeNode 12 85 12 [3,5,7,11,1,0,10,9,0,2,4] [] [] t156940 = true := by
  decide +kernel
def t156939 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156939_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,10,9,0,2,4] [11] [] t156939 = true := by
  decide +kernel
def t156938 : CertTree := (.dual 10000 [(769,p 0x44831468a41852082902),(1539,p 0x3c63142908)] [])
theorem t156938_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,9,10,11,2,4] [] [] t156938 = true := by
  decide +kernel
def t156937 : CertTree := (.conflictDup 1 3 4 6)
theorem t156937_ok : checkTreeNode 12 85 12 [3,5,7,0,1,11,9,10,0,2,4] [] [] t156937 = true := by
  decide +kernel
def t156936 : CertTree := (.conflictDup 2 5 6 8)
theorem t156936_ok : checkTreeNode 12 85 12 [3,5,7,11,1,0,9,10,0,2,4] [] [] t156936 = true := by
  decide +kernel
def t156935 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156935_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,9,10,0,2,4] [11] [] t156935 = true := by
  decide +kernel
def t117012 : CertTree := (.branch false t156963 [(3,t156964),(5,t156965),(8,t156966)])
theorem t117012_ok : checkTreeNode 12 85 11 [3,7,5,0,1,0,9,8,0,2,4] [] [] t117012 = true := by
  dsimp only [t117012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156963_ok,t156964_ok,t156965_ok,t156966_ok]
  decide +kernel
def t117011 : CertTree := (.branch false t156959 [(3,t156960),(5,t156961),(8,t156962)])
theorem t117011_ok : checkTreeNode 12 85 11 [3,7,5,0,1,0,8,9,0,2,4] [] [] t117011 = true := by
  dsimp only [t117011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156959_ok,t156960_ok,t156961_ok,t156962_ok]
  decide +kernel
def t117010 : CertTree := (.conflictDup 6 8 8 11)
theorem t117010_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,9,7,10,2,4] [] [] t117010 = true := by
  decide +kernel
def t117009 : CertTree := (.advance 4 6 t156958)
theorem t117009_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,9,7,0,2,4] [] [] t117009 = true := by
  dsimp only [t117009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156958_ok]
  decide +kernel
def t117008 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t117008_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,9,7,0,2,4] [] [] t117008 = true := by
  decide +kernel
def t117007 : CertTree := (.branch false t156954 [(3,t156955),(5,t156956),(8,t156957)])
theorem t117007_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,9,7,0,2,4] [] [] t117007 = true := by
  dsimp only [t117007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156954_ok,t156955_ok,t156956_ok,t156957_ok]
  decide +kernel
def t117006 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117006_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,9,7,0,2,4] [10] [] t117006 = true := by
  decide +kernel
def t117005 : CertTree := (.branch false t156949 [(2,t156950),(3,t156951),(6,t156952),(8,t156953)])
theorem t117005_ok : checkTreeNode 12 85 11 [3,5,0,0,1,9,0,7,0,2,4] [] [] t117005 = true := by
  dsimp only [t117005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156949_ok,t156950_ok,t156951_ok,t156952_ok,t156953_ok]
  decide +kernel
def t117004 : CertTree := (.conflictDup 0 3 7 9)
theorem t117004_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,0,7,10,2,4] [] [] t117004 = true := by
  decide +kernel
def t117003 : CertTree := (.conflictDup 0 3 6 8)
theorem t117003_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,10,7,0,2,4] [] [] t117003 = true := by
  decide +kernel
def t117002 : CertTree := (.advance 4 6 t156948)
theorem t117002_ok : checkTreeNode 12 85 11 [3,5,9,0,1,10,0,7,0,2,4] [] [] t117002 = true := by
  dsimp only [t117002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156948_ok]
  decide +kernel
def t117001 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t117001_ok : checkTreeNode 12 85 11 [3,5,9,10,1,0,0,7,0,2,4] [] [] t117001 = true := by
  decide +kernel
def t117000 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117000_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,0,7,0,2,4] [10] [] t117000 = true := by
  decide +kernel
def t116999 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t116999_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,10,9,2,4] [] [] t116999 = true := by
  decide +kernel
def t116998 : CertTree := (.conflictDup 4 6 8 10)
theorem t116998_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,7,0,9,2,4] [] [] t116998 = true := by
  decide +kernel
def t116997 : CertTree := (.conflictDup 3 5 8 10)
theorem t116997_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,7,0,9,2,4] [] [] t116997 = true := by
  decide +kernel
def t116996 : CertTree := (.conflictDup 1 3 8 11)
theorem t116996_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,7,0,9,2,4] [] [] t116996 = true := by
  decide +kernel
def t116995 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116995_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,0,9,2,4] [10] [] t116995 = true := by
  decide +kernel
def t116994 : CertTree := (.conflictDup 6 8 8 11)
theorem t116994_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,9,10,2,4] [] [] t116994 = true := by
  decide +kernel
def t116993 : CertTree := (.advance 4 6 t156947)
theorem t116993_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,7,9,0,2,4] [] [] t116993 = true := by
  dsimp only [t116993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156947_ok]
  decide +kernel
def t116992 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116992_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,7,9,0,2,4] [] [] t116992 = true := by
  decide +kernel
def t116991 : CertTree := (.branch false t156943 [(3,t156944),(5,t156945),(8,t156946)])
theorem t116991_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,7,9,0,2,4] [] [] t116991 = true := by
  dsimp only [t116991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156943_ok,t156944_ok,t156945_ok,t156946_ok]
  decide +kernel
def t116990 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116990_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,9,0,2,4] [10] [] t116990 = true := by
  decide +kernel
def t116989 : CertTree := (.dual 2 [(1,p 0x22420e3463142908)] [])
theorem t116989_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,7,0,10,2,4] [] [] t116989 = true := by
  decide +kernel
def t116988 : CertTree := (.conflictDup 0 3 6 8)
theorem t116988_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,7,10,0,2,4] [] [] t116988 = true := by
  decide +kernel
def t116987 : CertTree := (.conflictDup 0 3 5 7)
theorem t116987_ok : checkTreeNode 12 85 11 [3,5,9,0,1,10,7,0,0,2,4] [] [] t116987 = true := by
  decide +kernel
def t116986 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t116986_ok : checkTreeNode 12 85 11 [3,5,9,10,1,0,7,0,0,2,4] [] [] t116986 = true := by
  decide +kernel
def t116985 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116985_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,7,0,0,2,4] [10] [] t116985 = true := by
  decide +kernel
def t116984 : CertTree := (.conflictDup 1 3 8 10)
theorem t116984_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,0,9,10,2,4] [] [] t116984 = true := by
  decide +kernel
def t116983 : CertTree := (.branch false t156939 [(3,t156940),(5,t156941),(8,t156942)])
theorem t116983_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,10,9,0,2,4] [] [] t116983 = true := by
  dsimp only [t116983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156939_ok,t156940_ok,t156941_ok,t156942_ok]
  decide +kernel
def t116982 : CertTree := (.dual 2 [(1,p 0x14948739c2908),(1,p 0x39ce)] [])
theorem t116982_ok : checkTreeNode 12 85 11 [3,5,7,0,1,10,0,9,0,2,4] [] [] t116982 = true := by
  decide +kernel
def t116981 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t116981_ok : checkTreeNode 12 85 11 [3,5,7,10,1,0,0,9,0,2,4] [] [] t116981 = true := by
  decide +kernel
def t116980 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116980_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,0,9,0,2,4] [10] [] t116980 = true := by
  decide +kernel
def t116979 : CertTree := (.conflictDup 1 3 8 10)
theorem t116979_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,9,0,10,2,4] [] [] t116979 = true := by
  decide +kernel
def t116978 : CertTree := (.branch false t156935 [(3,t156936),(5,t156937),(8,t156938)])
theorem t116978_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,9,10,0,2,4] [] [] t116978 = true := by
  dsimp only [t116978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156935_ok,t156936_ok,t156937_ok,t156938_ok]
  decide +kernel
def t116977 : CertTree := (.dual 4 [(1,p 0x1744841c2908),(1,p 0x4c84202908)] [])
theorem t116977_ok : checkTreeNode 12 85 11 [3,5,7,0,1,10,9,0,0,2,4] [] [] t116977 = true := by
  decide +kernel
def t116976 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t116976_ok : checkTreeNode 12 85 11 [3,5,7,10,1,0,9,0,0,2,4] [] [] t116976 = true := by
  decide +kernel
def t116975 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116975_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,9,0,0,2,4] [10] [] t116975 = true := by
  decide +kernel
def t77994 : CertTree := (.conflictDup 0 2 8 10)
theorem t77994_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,7,0,9,2,4] [] [] t77994 = true := by
  decide +kernel
def t77993 : CertTree := (.conflictDup 0 3 6 8)
theorem t77993_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,7,9,0,2,4] [] [] t77993 = true := by
  decide +kernel
def t77992 : CertTree := (.conflictDup 0 3 5 7)
theorem t77992_ok : checkTreeNode 12 85 10 [3,8,5,0,1,9,7,0,0,2,4] [] [] t77992 = true := by
  decide +kernel
def t77991 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t77991_ok : checkTreeNode 12 85 10 [3,8,5,9,1,0,7,0,0,2,4] [] [] t77991 = true := by
  decide +kernel
def t77990 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77990_ok : checkTreeNode 12 85 10 [3,8,5,0,1,0,7,0,0,2,4] [9] [] t77990 = true := by
  decide +kernel
def t77989 : CertTree := (.conflictDup 0 3 8 11)
theorem t77989_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,0,8,9,2,4] [] [] t77989 = true := by
  decide +kernel
def t77988 : CertTree := (.advance 0 2 t117012)
theorem t77988_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,9,8,0,2,4] [] [] t77988 = true := by
  dsimp only [t77988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117012_ok]
  decide +kernel
def t77987 : CertTree := (.conflictDup 0 2 4 6)
theorem t77987_ok : checkTreeNode 12 85 10 [3,7,5,0,1,9,0,8,0,2,4] [] [] t77987 = true := by
  decide +kernel
def t77986 : CertTree := (.conflictDup 0 2 3 5)
theorem t77986_ok : checkTreeNode 12 85 10 [3,7,5,9,1,0,0,8,0,2,4] [] [] t77986 = true := by
  decide +kernel
def t77985 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t77985_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,0,8,0,2,4] [9] [] t77985 = true := by
  decide +kernel
def t77984 : CertTree := (.conflictDup 0 3 8 11)
theorem t77984_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,8,0,9,2,4] [] [] t77984 = true := by
  decide +kernel
def t77983 : CertTree := (.advance 0 2 t117011)
theorem t77983_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,8,9,0,2,4] [] [] t77983 = true := by
  dsimp only [t77983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117011_ok]
  decide +kernel
def t77982 : CertTree := (.conflictDup 0 2 4 6)
theorem t77982_ok : checkTreeNode 12 85 10 [3,7,5,0,1,9,8,0,0,2,4] [] [] t77982 = true := by
  decide +kernel
def t77981 : CertTree := (.conflictDup 0 2 3 5)
theorem t77981_ok : checkTreeNode 12 85 10 [3,7,5,9,1,0,8,0,0,2,4] [] [] t77981 = true := by
  decide +kernel
def t77980 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t77980_ok : checkTreeNode 12 85 10 [3,7,5,0,1,0,8,0,0,2,4] [9] [] t77980 = true := by
  decide +kernel
def t77979 : CertTree := (.dual 10000 [(625,p 0x2a890628f2c518828c2),(1250,p 0x2278c628b1c318818c2),(208,p 0x1e68c628b1c318818c2),(417,p 0xf3463142908)] [])
theorem t77979_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,0,7,9,2,4] [] [] t77979 = true := by
  decide +kernel
def t77978 : CertTree := (.branch false t117006 [(2,t117007),(3,t117008),(5,t117009),(8,t117010)])
theorem t77978_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,9,7,0,2,4] [] [] t77978 = true := by
  dsimp only [t77978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117006_ok,t117007_ok,t117008_ok,t117009_ok,t117010_ok]
  decide +kernel
def t77977 : CertTree := (.advance 4 6 t117005)
theorem t77977_ok : checkTreeNode 12 85 10 [3,5,0,0,1,9,0,7,0,2,4] [] [] t77977 = true := by
  dsimp only [t77977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117005_ok]
  decide +kernel
def t77976 : CertTree := (.dual 10002 [(968,p 0xb969417448314398834518828c2),(322,p 0xa92940f34631418c6),(323,p 0x25291a318a)] [])
theorem t77976_ok : checkTreeNode 12 85 10 [3,5,0,9,1,0,0,7,0,2,4] [] [] t77976 = true := by
  decide +kernel
def t77975 : CertTree := (.branch false t117000 [(3,t117001),(5,t117002),(6,t117003),(8,t117004)])
theorem t77975_ok : checkTreeNode 12 85 10 [3,5,9,0,1,0,0,7,0,2,4] [] [] t77975 = true := by
  dsimp only [t77975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117000_ok,t117001_ok,t117002_ok,t117003_ok,t117004_ok]
  decide +kernel
def t77974 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77974_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,0,7,0,2,4] [9] [] t77974 = true := by
  decide +kernel
def t77973 : CertTree := (.branch false t116995 [(2,t116996),(3,t116997),(5,t116998),(7,t116999)])
theorem t77973_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,7,0,9,2,4] [] [] t77973 = true := by
  dsimp only [t77973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116995_ok,t116996_ok,t116997_ok,t116998_ok,t116999_ok]
  decide +kernel
def t77972 : CertTree := (.branch false t116990 [(2,t116991),(3,t116992),(5,t116993),(8,t116994)])
theorem t77972_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,7,9,0,2,4] [] [] t77972 = true := by
  dsimp only [t77972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116990_ok,t116991_ok,t116992_ok,t116993_ok,t116994_ok]
  decide +kernel
def t77971 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77971_ok : checkTreeNode 12 85 10 [3,5,0,0,1,9,7,0,0,2,4] [] [] t77971 = true := by
  decide +kernel
def t77970 : CertTree := (.dual 10003 [(256,p 0xbae5a0e448314398834518828c2),(513,p 0xbae520e448314398834518828c2),(257,p 0xbae520e44831439882c518828c2),(512,p 0x1521081a318a),(513,p 0x4a52)] [])
theorem t77970_ok : checkTreeNode 12 85 10 [3,5,0,9,1,0,7,0,0,2,4] [] [] t77970 = true := by
  decide +kernel
def t77969 : CertTree := (.branch false t116985 [(3,t116986),(5,t116987),(7,t116988),(8,t116989)])
theorem t77969_ok : checkTreeNode 12 85 10 [3,5,9,0,1,0,7,0,0,2,4] [] [] t77969 = true := by
  dsimp only [t77969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116985_ok,t116986_ok,t116987_ok,t116988_ok,t116989_ok]
  decide +kernel
def t77968 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77968_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,7,0,0,2,4] [9] [] t77968 = true := by
  decide +kernel
def t77967 : CertTree := (.conflictDup 0 3 8 11)
theorem t77967_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,0,0,9,2,4] [] [] t77967 = true := by
  decide +kernel
def t77966 : CertTree := (.branch false t116980 [(3,t116981),(5,t116982),(6,t116983),(8,t116984)])
theorem t77966_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,0,9,0,2,4] [] [] t77966 = true := by
  dsimp only [t77966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116980_ok,t116981_ok,t116982_ok,t116983_ok,t116984_ok]
  decide +kernel
def t77965 : CertTree := (.branch false t116975 [(3,t116976),(5,t116977),(7,t116978),(8,t116979)])
theorem t77965_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,9,0,0,2,4] [] [] t77965 = true := by
  dsimp only [t77965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116975_ok,t116976_ok,t116977_ok,t116978_ok,t116979_ok]
  decide +kernel
def t77964 : CertTree := (.dual 10000 [(714,p 0xbae990730839468c41852082902),(715,p 0x2e9a239cc1ce5162906),(2142,p 0x9a239ce)] [])
theorem t77964_ok : checkTreeNode 12 85 10 [3,5,7,0,1,9,0,0,0,2,4] [] [] t77964 = true := by
  decide +kernel
def t77963 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t77963_ok : checkTreeNode 12 85 10 [3,5,7,9,1,0,0,0,0,2,4] [] [] t77963 = true := by
  decide +kernel
def t77962 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t77962_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,0,0,0,2,4] [9] [] t77962 = true := by
  decide +kernel
def t42314 : CertTree := (.dual 10000 [(833,p 0x5c941c78e628b14830e1882),(1667,p 0x4c841c78e628b14830e1882)] [])
theorem t42314_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,7,0,8,2,4] [] [] t42314 = true := by
  decide +kernel
def t42313 : CertTree := (.dual 10001 [(667,p 0xb96940b49c890628f1883162882),(333,p 0xb96940949c890628b14830e1882),(333,p 0x5ca4a0890628b14830e1882)] [])
theorem t42313_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,7,8,0,2,4] [] [] t42313 = true := by
  decide +kernel
def t42312 : CertTree := (.dual 101 [(3,p 0xbae5a0e2d0616829120831e3082),(2,p 0xbae5a0e290610828f1c831a3082),(11,p 0x2e890838910830e1882),(1,p 0x1321080e1882)] [])
theorem t42312_ok : checkTreeNode 12 85 9 [3,0,5,0,1,8,7,0,0,2,4] [] [] t42312 = true := by
  decide +kernel
def t42311 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398818c3162882),(1,p 0x5d7250722398a18c4122082),(2,p 0x5d7210722398a18c4122082),(3,p 0x2e890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t42311_ok : checkTreeNode 12 85 9 [3,0,5,8,1,0,7,0,0,2,4] [] [] t42311 = true := by
  decide +kernel
def t42310 : CertTree := (.branch false t77990 [(3,t77991),(5,t77992),(7,t77993),(8,t77994)])
theorem t42310_ok : checkTreeNode 12 85 9 [3,8,5,0,1,0,7,0,0,2,4] [] [] t42310 = true := by
  dsimp only [t42310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77990_ok,t77991_ok,t77992_ok,t77993_ok,t77994_ok]
  decide +kernel
def t42309 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t42309_ok : checkTreeNode 12 85 9 [3,0,5,0,1,0,7,0,0,2,4] [8] [] t42309 = true := by
  decide +kernel
def t42308 : CertTree := (.conflictDup 0 2 8 10)
theorem t42308_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,0,8,2,4] [] [] t42308 = true := by
  decide +kernel
def t42307 : CertTree := (.branch false t77985 [(3,t77986),(5,t77987),(6,t77988),(8,t77989)])
theorem t42307_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,8,0,2,4] [] [] t42307 = true := by
  dsimp only [t42307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77985_ok,t77986_ok,t77987_ok,t77988_ok,t77989_ok]
  decide +kernel
def t42306 : CertTree := (.branch false t77980 [(3,t77981),(5,t77982),(7,t77983),(8,t77984)])
theorem t42306_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,8,0,0,2,4] [] [] t42306 = true := by
  dsimp only [t42306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77980_ok,t77981_ok,t77982_ok,t77983_ok,t77984_ok]
  decide +kernel
def t42305 : CertTree := (.dual 10004 [(556,p 0xbae890730839468c41852082902),(277,p 0xba288e73073942908),(1945,p 0x1744739c2908),(3611,p 0x2239ce)] [])
theorem t42305_ok : checkTreeNode 12 85 9 [3,7,5,0,1,8,0,0,0,2,4] [] [] t42305 = true := by
  decide +kernel
def t42304 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t42304_ok : checkTreeNode 12 85 9 [3,7,5,8,1,0,0,0,0,2,4] [] [] t42304 = true := by
  decide +kernel
def t42303 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t42303_ok : checkTreeNode 12 85 9 [3,7,5,0,1,0,0,0,0,2,4] [8] [] t42303 = true := by
  decide +kernel
def t42302 : CertTree := (.branch false t77974 [(2,t77975),(3,t77976),(5,t77977),(6,t77978),(8,t77979)])
theorem t42302_ok : checkTreeNode 12 85 9 [3,5,0,0,1,0,0,7,0,2,4] [] [] t42302 = true := by
  dsimp only [t42302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77974_ok,t77975_ok,t77976_ok,t77977_ok,t77978_ok,t77979_ok]
  decide +kernel
def t42301 : CertTree := (.branch false t77968 [(2,t77969),(3,t77970),(5,t77971),(7,t77972),(8,t77973)])
theorem t42301_ok : checkTreeNode 12 85 9 [3,5,0,0,1,0,7,0,0,2,4] [] [] t42301 = true := by
  dsimp only [t42301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77968_ok,t77969_ok,t77970_ok,t77971_ok,t77972_ok,t77973_ok]
  decide +kernel
def t42300 : CertTree := (.branch false t77962 [(3,t77963),(5,t77964),(6,t77965),(7,t77966),(8,t77967)])
theorem t42300_ok : checkTreeNode 12 85 9 [3,5,7,0,1,0,0,0,0,2,4] [] [] t42300 = true := by
  dsimp only [t42300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77962_ok,t77963_ok,t77964_ok,t77965_ok,t77966_ok,t77967_ok]
  decide +kernel
def t21123 : CertTree := (.dual 16 [(3,p 0xba278e628b14830e1882),(1,p 0x89e78e628b14830e1882)] [])
theorem t21123_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,0,7,2,4] [] [] t21123 = true := by
  decide +kernel
def t21122 : CertTree := (.dual 10000 [(667,p 0x172d282e890628d1883162882),(666,p 0x172d2822890628d14830e1882)] [])
theorem t21122_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,7,0,2,4] [] [] t21122 = true := by
  decide +kernel
def t21121 : CertTree := (.branch false t42309 [(1,t42310),(3,t42311),(5,t42312),(7,t42313),(8,t42314)])
theorem t21121_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,7,0,0,2,4] [] [] t21121 = true := by
  dsimp only [t21121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42309_ok,t42310_ok,t42311_ok,t42312_ok,t42313_ok,t42314_ok]
  decide +kernel
def t21120 : CertTree := (.dual 10003 [(208,p 0x175d72ce616728f1c831a3082),(209,p 0x175d728e614728f1c831a3082),(833,p 0x175511ce60e728d14830e1882),(417,p 0x84201084),(2083,p 0x1084)] [])
theorem t21120_ok : checkTreeNode 12 85 8 [3,0,5,0,1,7,0,0,0,2,4] [] [] t21120 = true := by
  decide +kernel
def t21119 : CertTree := (.dual 48 [(2,p 0x175d74c8314398818c3162882),(1,p 0xbae9a2398a18c4122082),(2,p 0xbae8a2398a18c4122082),(3,p 0x5d144f18c50e1882),(1,p 0x44f18c60a1082)] [])
theorem t21119_ok : checkTreeNode 12 85 8 [3,0,5,7,1,0,0,0,0,2,4] [] [] t21119 = true := by
  decide +kernel
def t21118 : CertTree := (.branch false t42303 [(3,t42304),(5,t42305),(6,t42306),(7,t42307),(8,t42308)])
theorem t21118_ok : checkTreeNode 12 85 8 [3,7,5,0,1,0,0,0,0,2,4] [] [] t21118 = true := by
  dsimp only [t21118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42303_ok,t42304_ok,t42305_ok,t42306_ok,t42307_ok,t42308_ok]
  decide +kernel
def t21117 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t21117_ok : checkTreeNode 12 85 8 [3,0,5,0,1,0,0,0,0,2,4] [7] [] t21117 = true := by
  decide +kernel
def t21116 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4),(1,p 0x39ce)] [])
theorem t21116_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,0,0,7,2,4] [] [] t21116 = true := by
  decide +kernel
def t21115 : CertTree := (.advance 0 2 t42302)
theorem t21115_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,0,7,0,2,4] [] [] t21115 = true := by
  dsimp only [t21115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42302_ok]
  decide +kernel
def t21114 : CertTree := (.advance 0 2 t42301)
theorem t21114_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,7,0,0,2,4] [] [] t21114 = true := by
  dsimp only [t21114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42301_ok]
  decide +kernel
def t21113 : CertTree := (.conflictDup 0 2 4 6)
theorem t21113_ok : checkTreeNode 12 85 8 [3,5,0,0,1,7,0,0,0,2,4] [] [] t21113 = true := by
  decide +kernel
def t21112 : CertTree := (.conflictDup 0 2 3 5)
theorem t21112_ok : checkTreeNode 12 85 8 [3,5,0,7,1,0,0,0,0,2,4] [] [] t21112 = true := by
  decide +kernel
def t21111 : CertTree := (.advance 0 2 t42300)
theorem t21111_ok : checkTreeNode 12 85 8 [3,5,7,0,1,0,0,0,0,2,4] [] [] t21111 = true := by
  dsimp only [t21111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42300_ok]
  decide +kernel
def t21110 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21110_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,0,0,0,2,4] [7] [] t21110 = true := by
  decide +kernel
def t10030 : CertTree := (.branch false t21117 [(1,t21118),(3,t21119),(5,t21120),(6,t21121),(7,t21122),(8,t21123)])
theorem t10030_ok : checkTreeNode 12 85 7 [3,0,5,0,1,0,0,0,0,2,4] [] [] t10030 = true := by
  dsimp only [t10030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21117_ok,t21118_ok,t21119_ok,t21120_ok,t21121_ok,t21122_ok,t21123_ok]
  decide +kernel
def t10029 : CertTree := (.branch false t21110 [(2,t21111),(3,t21112),(5,t21113),(6,t21114),(7,t21115),(8,t21116)])
theorem t10029_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,0,0,2,4] [] [] t10029 = true := by
  dsimp only [t10029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21110_ok,t21111_ok,t21112_ok,t21113_ok,t21114_ok,t21115_ok,t21116_ok]
  decide +kernel
def t4052 : CertTree := (.dual 10001 [(714,p 0x1754f1cc51a58e1882),(238,p 0x1544f1cc51a58e1882),(715,p 0x1544f1cc51658e1882),(1190,p 0x113cd18c51638a1082),(476,p 0x739c38a1082)] [])
theorem t4052_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,0,5,2,4] [] [] t4052 = true := by
  decide +kernel
def t4051 : CertTree := (.dual 10000 [(345,p 0x2e5a505d120c51a6962882),(345,p 0x2e5a5055120c51a5962882),(689,p 0x2e5a5045120c51a58e1882),(1724,p 0x1084)] [])
theorem t4051_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,5,0,2,4] [] [] t4051 = true := by
  decide +kernel
def t4050 : CertTree := (.dual 10000 [(833,p 0x2eb96839120c51e5962882),(834,p 0x2e890838f1cc51638e1882)] [])
theorem t4050_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,5,0,0,2,4] [] [] t4050 = true := by
  decide +kernel
def t4049 : CertTree := (.conflictDup 4 6 9 11)
theorem t4049_ok : checkTreeNode 12 85 6 [3,0,0,0,1,5,0,0,0,2,4] [] [] t4049 = true := by
  decide +kernel
def t4048 : CertTree := (.conflictDup 3 5 9 11)
theorem t4048_ok : checkTreeNode 12 85 6 [3,0,0,5,1,0,0,0,0,2,4] [] [] t4048 = true := by
  decide +kernel
def t4047 : CertTree := (.advance 9 11 t10030)
theorem t4047_ok : checkTreeNode 12 85 6 [3,0,5,0,1,0,0,0,0,2,4] [] [] t4047 = true := by
  dsimp only [t4047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10030_ok]
  decide +kernel
def t4046 : CertTree := (.advance 9 11 t10029)
theorem t4046_ok : checkTreeNode 12 85 6 [3,5,0,0,1,0,0,0,0,2,4] [] [] t4046 = true := by
  dsimp only [t4046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10029_ok]
  decide +kernel
def t4045 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e6962882),(1,p 0x5d74d11cc51a5922082),(2,p 0x5d74511cc51a4922082),(3,p 0x5d144f18c51638e1882),(1,p 0x89e318c10840a1082)] [])
theorem t4045_ok : checkTreeNode 12 85 6 [3,0,0,0,1,0,0,0,0,2,4] [5] [] t4045 = true := by
  decide +kernel
def t4044 : CertTree := (.conflictDup 0 2 9 11)
theorem t4044_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,0,0,2,5] [] [] t4044 = true := by
  decide +kernel
def t4043 : CertTree := (.conflictDup 0 2 8 10)
theorem t4043_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,0,5,2,0] [] [] t4043 = true := by
  decide +kernel
def t4042 : CertTree := (.dual 10002 [(222,p 0xb96b5172d282a990628f34618828c2),(222,p 0xb96b5172d282a890628f2c518828c2),(371,p 0xb96b5172d282a890628d2c518828c2),(296,p 0xb96b51729282278e628d1c318818c2),(370,p 0xb96b51725282278e628b1c318818c2),(75,p 0xb96b51725281e78c628b1c318818c2)] [])
theorem t4042_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,5,0,2,0] [] [] t4042 = true := by
  decide +kernel
def t4041 : CertTree := (.dual 10002 [(222,p 0xb96b5175ca41c990628f34618828c2),(222,p 0xb96b5175ca41c890628f2c518828c2),(371,p 0xb96b5175ca41c890628d2c518828c2),(296,p 0xb96b51754841c78e628d1c318818c2),(370,p 0xb96b5174c841c78e628b1c318818c2),(75,p 0x2e5ad45c942078c628b1c318818c2)] [])
theorem t4041_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,5,0,0,2,0] [] [] t4041 = true := by
  decide +kernel
def t4040 : CertTree := (.dual 10002 [(222,p 0xb96b5175d524e610728f34618828c2),(222,p 0xb96b5175d520e610728f2c518828c2),(371,p 0xb96b5175d520e610728d2c518828c2),(296,p 0xb96b5175511ce60e728d1c318818c2),(370,p 0xb96b5174d11ce60e728b1c318818c2),(75,p 0x5cb5a8ba678e730b1c318818c2)] [])
theorem t4040_ok : checkTreeNode 12 85 6 [3,4,0,0,1,5,0,0,0,2,0] [] [] t4040 = true := by
  decide +kernel
def t4039 : CertTree := (.dual 10002 [(222,p 0xb96b5175d54c8314398834618828c2),(222,p 0xb96b5175d544831439882c518828c2),(371,p 0xb96b5175d544831431882c518828c2),(296,p 0xb96b5175513c731431881c318818c2),(370,p 0x5cb5a8ba689e398a1c318818c2),(75,p 0x5cb5a8ba679e318a1c318818c2)] [])
theorem t4039_ok : checkTreeNode 12 85 6 [3,4,0,5,1,0,0,0,0,2,0] [] [] t4039 = true := by
  decide +kernel
def t4038 : CertTree := (.dual 10002 [(222,p 0xb96b5175d54c831478c41862082902),(222,p 0xb96b5175d544831478a41852082902),(371,p 0xb96b5175d544831468a41852082902),(296,p 0xb96b5175513c73143108),(370,p 0xb96b5174d13c73142908),(75,p 0xb96b5174cf3c63142908)] [])
theorem t4038_ok : checkTreeNode 12 85 6 [3,4,5,0,1,0,0,0,0,2,0] [] [] t4038 = true := by
  decide +kernel
def t4037 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t4037_ok : checkTreeNode 12 85 6 [3,4,0,0,1,0,0,0,0,2,0] [5] [] t4037 = true := by
  decide +kernel
def t1366 : CertTree := (.branch false t4045 [(1,t4046),(2,t4047),(3,t4048),(5,t4049),(6,t4050),(7,t4051),(8,t4052)])
theorem t1366_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,0,0,2,4] [] [] t1366 = true := by
  dsimp only [t1366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4045_ok,t4046_ok,t4047_ok,t4048_ok,t4049_ok,t4050_ok,t4051_ok,t4052_ok]
  decide +kernel
def t1365 : CertTree := (.dual 10001 [(1045,p 0x172d6a16b49754f1cc51a58e1882),(298,p 0x172d6a16b49544f1cc51658e1882),(150,p 0x172d6a16b4933cf1cc51658e1882),(298,p 0x172d6a16b4933cf1cc51638e1882),(224,p 0x172d6a16b4913cd18c51638e1882),(373,p 0x172d6a16b4913cd18c51638a1082),(597,p 0x172d6a16b48f18c61638a1082)] [])
theorem t1365_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,0,4,2,0] [] [] t1365 = true := by
  decide +kernel
def t1364 : CertTree := (.dual 10000 [(345,p 0x172d6a2e5a505d120c51a6962882),(345,p 0x172d6a2e5a5055120c51a5962882),(689,p 0x172d6a2e5a5045120c51a58e1882),(1724,p 0xb5ac1084),(2414,p 0x5ad6)] [])
theorem t1364_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,4,0,2,0] [] [] t1364 = true := by
  decide +kernel
def t1363 : CertTree := (.dual 10000 [(833,p 0x172d6a2eb96839120c51e5962882),(834,p 0x172d6a2e890838f1cc51638e1882)] [])
theorem t1363_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,4,0,0,2,0] [] [] t1363 = true := by
  decide +kernel
def t1362 : CertTree := (.dual 9998 [(294,p 0x172d6a2ebae51cc28e52279a3082),(294,p 0x172d6a2ebaa49cc24e51e69a3082),(294,p 0x172d6a2e9a239cc1ce51a38e1882),(294,p 0x172d6a2e99e39cc1ce51a38e1882),(883,p 0x2e5ad44c842038a1082),(882,p 0x5ad6)] [])
theorem t1362_ok : checkTreeNode 12 85 5 [3,0,0,0,1,4,0,0,0,2,0] [] [] t1362 = true := by
  decide +kernel
def t1361 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t1361_ok : checkTreeNode 12 85 5 [3,0,0,4,1,0,0,0,0,2,0] [] [] t1361 = true := by
  decide +kernel
def t1360 : CertTree := (.dual 10000 [(833,p 0x172d6a2ebaa890628d1883162882),(834,p 0x5cb5a8ba689e398a14840e1882)] [])
theorem t1360_ok : checkTreeNode 12 85 5 [3,0,4,0,1,0,0,0,0,2,0] [] [] t1360 = true := by
  decide +kernel
def t1359 : CertTree := (.branch false t4037 [(2,t4038),(3,t4039),(5,t4040),(6,t4041),(7,t4042),(8,t4043),(10,t4044)])
theorem t1359_ok : checkTreeNode 12 85 5 [3,4,0,0,1,0,0,0,0,2,0] [] [] t1359 = true := by
  dsimp only [t1359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4037_ok,t4038_ok,t4039_ok,t4040_ok,t4041_ok,t4042_ok,t4043_ok,t4044_ok]
  decide +kernel
def t1358 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d320c51e6962882),(1,p 0x2e5ad45d74d11cc51a5922082),(2,p 0x2e5ad45d74511cc51a4922082),(3,p 0x2e5ad45d144f18c51638e1882),(1,p 0x5cb5a889e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1358_ok : checkTreeNode 12 85 5 [3,0,0,0,1,0,0,0,0,2,0] [4] [] t1358 = true := by
  decide +kernel
def t339 : CertTree := (.dual 10003 [(93,p 0x2e5ad42d692eba6498a3cd2cb),(561,p 0x2e5ad42d692eba6418a3cd2cb),(94,p 0x2e5ad42d692eba6418a3cb2cb),(327,p 0x2e5ad42d692679e398a2c71c7),(514,p 0x2e5ad42d692679a318a2c71c7),(93,p 0xb96b50b5a479a318a2c7145),(94,p 0x5cb5a839ce145),(280,p 0x5ad6143),(2991,p 0x16b583)] [])
theorem t339_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,0,3,2,0] [] [] t339 = true := by
  decide +kernel
def t338 : CertTree := (.dual 10000 [(345,p 0x2e5ad45cb4a0ba2418a34d2cb),(345,p 0x2e5ad45cb4a0aa2418a34b2cb),(689,p 0x2e5ad45cb4a08a2418a34b1c7),(1724,p 0x5ad6143),(2414,p 0x16b583)] [])
theorem t338_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,3,0,2,0] [] [] t338 = true := by
  decide +kernel
def t337 : CertTree := (.dual 10000 [(106,p 0x2e5ad45d72d072e598a4513cf),(639,p 0x2e5ad45d72d0722418a3cb2cb),(851,p 0x2e5ad45d121071e318a2c71c7),(106,p 0x5cb5a84a52145),(3298,p 0x16b583)] [])
theorem t337_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,3,0,0,2,0] [] [] t337 = true := by
  decide +kernel
def t336 : CertTree := (.dual 10003 [(349,p 0x2e5ad45d75cb39859ca44d34d),(297,p 0x2e5ad45d744839841ca34d34d),(78,p 0x2e5ad45d744739839ca3471c7),(658,p 0x172d6a2e8a239cc2c71c7),(13,p 0x5cb5a8a9084071c7),(259,p 0x172d6a2a4210145),(13,p 0x5cb5a84210145),(3333,p 0x16b583)] [])
theorem t336_ok : checkTreeNode 12 85 4 [0,0,0,0,1,3,0,0,0,2,0] [] [] t336 = true := by
  decide +kernel
def t335 : CertTree := (.dual 10003 [(81,p 0x2e5ad45d75d320c50e620d34d),(651,p 0x2e5ad45d75d320c50e620d2cb),(81,p 0x2e5ad45d74d11cc50e620d2cb),(163,p 0x2e5ad45d74d11cc50c620b249),(81,p 0x2e5ad45d53cf1cc50c620b249),(163,p 0x172d6a16948f3463143188145),(4552,p 0x16b583)] [])
theorem t335_ok : checkTreeNode 12 85 4 [0,0,0,3,1,0,0,0,0,2,0] [] [] t335 = true := by
  decide +kernel
def t334 : CertTree := (.dual 10000 [(588,p 0x2e5ad45d75d320c51e31062cb),(294,p 0x2e5ad45d755120c51a31062cb),(147,p 0x2e5ad45d144f1cc51629061c7),(368,p 0x5cb5a8ba279a318a1c7),(221,p 0x5cb5a89a279a318a1c7),(3382,p 0x16b583)] [])
theorem t334_ok : checkTreeNode 12 85 4 [0,0,3,0,1,0,0,0,0,2,0] [] [] t334 = true := by
  decide +kernel
def t333 : CertTree := (.dual 10001 [(714,p 0x2e5ad45d75d120c51e68c310b),(715,p 0x2e5ad45d544f1cc5163863107),(4285,p 0x16b583)] [])
theorem t333_ok : checkTreeNode 12 85 4 [0,3,0,0,1,0,0,0,0,2,0] [] [] t333 = true := by
  decide +kernel
def t332 : CertTree := (.branch false t1358 [(1,t1359),(2,t1360),(3,t1361),(5,t1362),(6,t1363),(7,t1364),(8,t1365),(10,t1366)])
theorem t332_ok : checkTreeNode 12 85 4 [3,0,0,0,1,0,0,0,0,2,0] [] [] t332 = true := by
  dsimp only [t332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1358_ok,t1359_ok,t1360_ok,t1361_ok,t1362_ok,t1363_ok,t1364_ok,t1365_ok,t1366_ok]
  decide +kernel
end Pure12L85
