import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210315 : CertTree := (.conflictDup 6 8 8 10)
theorem t210315_ok : checkTreeNode 12 85 17 [1,5,9,0,4,8,16,2,11,7,3] [] [] t210315 = true := by
  decide +kernel
def t210314 : CertTree := (.conflictDup 3 5 7 10)
theorem t210314_ok : checkTreeNode 12 85 17 [1,5,9,16,4,8,0,2,11,7,3] [] [] t210314 = true := by
  decide +kernel
def t210313 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210313_ok : checkTreeNode 12 85 17 [1,5,9,0,4,8,0,2,11,7,3] [16] [] t210313 = true := by
  decide +kernel
def t210312 : CertTree := (.conflictDup 4 7 8 10)
theorem t210312_ok : checkTreeNode 12 85 17 [1,5,9,0,4,8,11,2,16,7,3] [] [] t210312 = true := by
  decide +kernel
def t210311 : CertTree := (.conflictDup 2 4 4 8)
theorem t210311_ok : checkTreeNode 12 85 17 [1,5,9,16,4,8,11,2,0,7,3] [] [] t210311 = true := by
  decide +kernel
def t210310 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210310_ok : checkTreeNode 12 85 17 [1,5,9,0,4,8,11,2,0,7,3] [16] [] t210310 = true := by
  decide +kernel
def t208645 : CertTree := (.branch false t210313 [(3,t210314),(6,t210315)])
theorem t208645_ok : checkTreeNode 12 85 16 [1,5,9,0,4,8,0,2,11,7,3] [] [] t208645 = true := by
  dsimp only [t208645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210313_ok,t210314_ok,t210315_ok]
  decide +kernel
def t208644 : CertTree := (.branch false t210310 [(3,t210311),(8,t210312)])
theorem t208644_ok : checkTreeNode 12 85 16 [1,5,9,0,4,8,11,2,0,7,3] [] [] t208644 = true := by
  dsimp only [t208644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210310_ok,t210311_ok,t210312_ok]
  decide +kernel
def t208643 : CertTree := (.conflictDup 4 7 8 11)
theorem t208643_ok : checkTreeNode 12 85 16 [1,5,8,0,4,12,9,2,15,7,3] [] [] t208643 = true := by
  decide +kernel
def t208642 : CertTree := (.conflictDup 2 4 5 8)
theorem t208642_ok : checkTreeNode 12 85 16 [1,5,8,15,4,12,9,2,0,7,3] [] [] t208642 = true := by
  decide +kernel
def t208641 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208641_ok : checkTreeNode 12 85 16 [1,5,8,0,4,12,9,2,0,7,3] [15] [] t208641 = true := by
  decide +kernel
def t202944 : CertTree := (.advance 0 3 t208645)
theorem t202944_ok : checkTreeNode 12 85 15 [1,5,9,0,4,8,0,2,11,7,3] [] [] t202944 = true := by
  dsimp only [t202944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208645_ok]
  decide +kernel
def t202943 : CertTree := (.advance 0 3 t208644)
theorem t202943_ok : checkTreeNode 12 85 15 [1,5,9,0,4,8,11,2,0,7,3] [] [] t202943 = true := by
  dsimp only [t202943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208644_ok]
  decide +kernel
def t202942 : CertTree := (.conflictDup 6 8 8 10)
theorem t202942_ok : checkTreeNode 12 85 15 [1,5,0,8,4,13,14,2,9,7,3] [] [] t202942 = true := by
  decide +kernel
def t202941 : CertTree := (.conflictDup 1 3 8 11)
theorem t202941_ok : checkTreeNode 12 85 15 [1,5,14,8,4,13,0,2,9,7,3] [] [] t202941 = true := by
  decide +kernel
def t202940 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202940_ok : checkTreeNode 12 85 15 [1,5,0,8,4,13,0,2,9,7,3] [14] [] t202940 = true := by
  decide +kernel
def t202939 : CertTree := (.branch false t208641 [(3,t208642),(8,t208643)])
theorem t202939_ok : checkTreeNode 12 85 15 [1,5,8,0,4,12,9,2,0,7,3] [] [] t202939 = true := by
  dsimp only [t202939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208641_ok,t208642_ok,t208643_ok]
  decide +kernel
def t202938 : CertTree := (.conflictDup 5 7 7 11)
theorem t202938_ok : checkTreeNode 12 85 15 [1,5,0,11,4,8,14,2,7,10,3] [] [] t202938 = true := by
  decide +kernel
def t202937 : CertTree := (.conflictDup 0 3 8 11)
theorem t202937_ok : checkTreeNode 12 85 15 [1,5,14,11,4,8,0,2,7,10,3] [] [] t202937 = true := by
  decide +kernel
def t202936 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202936_ok : checkTreeNode 12 85 15 [1,5,0,11,4,8,0,2,7,10,3] [14] [] t202936 = true := by
  decide +kernel
def t202935 : CertTree := (.conflictDup 3 6 6 9)
theorem t202935_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,14,2,7,10,3] [] [] t202935 = true := by
  decide +kernel
def t202934 : CertTree := (.conflictDup 0 3 8 11)
theorem t202934_ok : checkTreeNode 12 85 15 [1,5,14,8,4,11,0,2,7,10,3] [] [] t202934 = true := by
  decide +kernel
def t202933 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t202933_ok : checkTreeNode 12 85 15 [1,5,0,8,4,11,0,2,7,10,3] [14] [] t202933 = true := by
  decide +kernel
def t189803 : CertTree := (.conflictDup 4 8 8 11)
theorem t189803_ok : checkTreeNode 12 85 14 [1,5,0,0,4,8,9,2,13,7,3] [] [] t189803 = true := by
  decide +kernel
def t189802 : CertTree := (.conflictDup 3 5 5 7)
theorem t189802_ok : checkTreeNode 12 85 14 [1,5,0,13,4,8,9,2,0,7,3] [] [] t189802 = true := by
  decide +kernel
def t189801 : CertTree := (.conflictDup 0 3 5 8)
theorem t189801_ok : checkTreeNode 12 85 14 [1,5,13,0,4,8,9,2,0,7,3] [] [] t189801 = true := by
  decide +kernel
def t189800 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t189800_ok : checkTreeNode 12 85 14 [1,5,0,0,4,8,9,2,0,7,3] [13] [] t189800 = true := by
  decide +kernel
def t189799 : CertTree := (.advance 1 3 t202944)
theorem t189799_ok : checkTreeNode 12 85 14 [1,5,9,0,4,8,0,2,11,7,3] [] [] t189799 = true := by
  dsimp only [t189799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202944_ok]
  decide +kernel
def t189798 : CertTree := (.advance 1 3 t202943)
theorem t189798_ok : checkTreeNode 12 85 14 [1,5,9,0,4,8,11,2,0,7,3] [] [] t189798 = true := by
  dsimp only [t189798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202943_ok]
  decide +kernel
def t189797 : CertTree := (.dual 11 [(1,p 0x44831431882c518828c2),(2,p 0x34631418c6)] [])
theorem t189797_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,13,2,9,7,3] [] [] t189797 = true := by
  decide +kernel
def t189796 : CertTree := (.branch false t202940 [(2,t202941),(6,t202942)])
theorem t189796_ok : checkTreeNode 12 85 14 [1,5,0,8,4,13,0,2,9,7,3] [] [] t189796 = true := by
  dsimp only [t189796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202940_ok,t202941_ok,t202942_ok]
  decide +kernel
def t189795 : CertTree := (.conflictDup 0 3 8 11)
theorem t189795_ok : checkTreeNode 12 85 14 [1,5,13,8,4,0,0,2,9,7,3] [] [] t189795 = true := by
  decide +kernel
def t189794 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t189794_ok : checkTreeNode 12 85 14 [1,5,0,8,4,0,0,2,9,7,3] [13] [] t189794 = true := by
  decide +kernel
def t189793 : CertTree := (.advance 0 3 t202939)
theorem t189793_ok : checkTreeNode 12 85 14 [1,5,8,0,4,12,9,2,0,7,3] [] [] t189793 = true := by
  dsimp only [t189793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202939_ok]
  decide +kernel
def t189792 : CertTree := (.branch false t202936 [(2,t202937),(6,t202938)])
theorem t189792_ok : checkTreeNode 12 85 14 [1,5,0,11,4,8,0,2,7,10,3] [] [] t189792 = true := by
  dsimp only [t189792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202936_ok,t202937_ok,t202938_ok]
  decide +kernel
def t189791 : CertTree := (.conflictDup 5 7 8 11)
theorem t189791_ok : checkTreeNode 12 85 14 [1,5,10,0,4,8,13,2,7,11,3] [] [] t189791 = true := by
  decide +kernel
def t189790 : CertTree := (.conflictDup 2 4 7 11)
theorem t189790_ok : checkTreeNode 12 85 14 [1,5,10,13,4,8,0,2,7,11,3] [] [] t189790 = true := by
  decide +kernel
def t189789 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t189789_ok : checkTreeNode 12 85 14 [1,5,10,0,4,8,0,2,7,11,3] [13] [] t189789 = true := by
  decide +kernel
def t189788 : CertTree := (.branch false t202933 [(2,t202934),(6,t202935)])
theorem t189788_ok : checkTreeNode 12 85 14 [1,5,0,8,4,11,0,2,7,10,3] [] [] t189788 = true := by
  dsimp only [t189788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202933_ok,t202934_ok,t202935_ok]
  decide +kernel
def t189787 : CertTree := (.conflictDup 5 7 8 11)
theorem t189787_ok : checkTreeNode 12 85 14 [1,5,0,0,4,7,13,2,8,9,3] [] [] t189787 = true := by
  decide +kernel
def t189786 : CertTree := (.conflictDup 3 5 8 10)
theorem t189786_ok : checkTreeNode 12 85 14 [1,5,0,13,4,7,0,2,8,9,3] [] [] t189786 = true := by
  decide +kernel
def t189785 : CertTree := (.conflictDup 0 3 7 10)
theorem t189785_ok : checkTreeNode 12 85 14 [1,5,13,0,4,7,0,2,8,9,3] [] [] t189785 = true := by
  decide +kernel
def t189784 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t189784_ok : checkTreeNode 12 85 14 [1,5,0,0,4,7,0,2,8,9,3] [13] [] t189784 = true := by
  decide +kernel
def t163621 : CertTree := (.branch false t189800 [(2,t189801),(3,t189802),(8,t189803)])
theorem t163621_ok : checkTreeNode 12 85 13 [1,5,0,0,4,8,9,2,0,7,3] [] [] t163621 = true := by
  dsimp only [t163621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189800_ok,t189801_ok,t189802_ok,t189803_ok]
  decide +kernel
def t163620 : CertTree := (.advance 7 9 t189799)
theorem t163620_ok : checkTreeNode 12 85 13 [1,5,9,0,4,8,0,2,11,7,3] [] [] t163620 = true := by
  dsimp only [t163620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189799_ok]
  decide +kernel
def t163619 : CertTree := (.advance 6 8 t189798)
theorem t163619_ok : checkTreeNode 12 85 13 [1,5,9,0,4,8,11,2,0,7,3] [] [] t163619 = true := by
  dsimp only [t163619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189798_ok]
  decide +kernel
def t163618 : CertTree := (.branch false t189794 [(2,t189795),(5,t189796),(6,t189797)])
theorem t163618_ok : checkTreeNode 12 85 13 [1,5,0,8,4,0,0,2,9,7,3] [] [] t163618 = true := by
  dsimp only [t163618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189794_ok,t189795_ok,t189796_ok,t189797_ok]
  decide +kernel
def t163617 : CertTree := (.conflictDup 0 3 7 9)
theorem t163617_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,9,2,12,7,3] [] [] t163617 = true := by
  decide +kernel
def t163616 : CertTree := (.advance 1 3 t189793)
theorem t163616_ok : checkTreeNode 12 85 13 [1,5,8,0,4,12,9,2,0,7,3] [] [] t163616 = true := by
  dsimp only [t163616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189793_ok]
  decide +kernel
def t163615 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t163615_ok : checkTreeNode 12 85 13 [1,5,8,12,4,0,9,2,0,7,3] [] [] t163615 = true := by
  decide +kernel
def t163614 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163614_ok : checkTreeNode 12 85 13 [1,5,8,0,4,0,9,2,0,7,3] [12] [] t163614 = true := by
  decide +kernel
def t163613 : CertTree := (.advance 9 11 t189792)
theorem t163613_ok : checkTreeNode 12 85 13 [1,5,0,11,4,8,0,2,7,10,3] [] [] t163613 = true := by
  dsimp only [t163613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189792_ok]
  decide +kernel
def t163612 : CertTree := (.branch false t189789 [(3,t189790),(6,t189791)])
theorem t163612_ok : checkTreeNode 12 85 13 [1,5,10,0,4,8,0,2,7,11,3] [] [] t163612 = true := by
  dsimp only [t163612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189789_ok,t189790_ok,t189791_ok]
  decide +kernel
def t163611 : CertTree := (.advance 9 11 t189788)
theorem t163611_ok : checkTreeNode 12 85 13 [1,5,0,8,4,11,0,2,7,10,3] [] [] t163611 = true := by
  dsimp only [t163611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189788_ok]
  decide +kernel
def t163610 : CertTree := (.dual 10 [(1,p 0x4c931478a41852082902)] [])
theorem t163610_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,7,2,12,8,3] [] [] t163610 = true := by
  decide +kernel
def t163609 : CertTree := (.conflictDup 0 3 4 6)
theorem t163609_ok : checkTreeNode 12 85 13 [1,5,10,0,4,12,7,2,0,8,3] [] [] t163609 = true := by
  decide +kernel
def t163608 : CertTree := (.conflictDup 0 3 3 5)
theorem t163608_ok : checkTreeNode 12 85 13 [1,5,10,12,4,0,7,2,0,8,3] [] [] t163608 = true := by
  decide +kernel
def t163607 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t163607_ok : checkTreeNode 12 85 13 [1,5,10,0,4,0,7,2,0,8,3] [12] [] t163607 = true := by
  decide +kernel
def t163606 : CertTree := (.branch false t189784 [(2,t189785),(3,t189786),(6,t189787)])
theorem t163606_ok : checkTreeNode 12 85 13 [1,5,0,0,4,7,0,2,8,9,3] [] [] t163606 = true := by
  dsimp only [t163606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189784_ok,t189785_ok,t189786_ok,t189787_ok]
  decide +kernel
def t126020 : CertTree := (.conflictDup 0 3 7 9)
theorem t126020_ok : checkTreeNode 12 85 12 [1,7,5,0,4,10,0,2,11,6,3] [] [] t126020 = true := by
  decide +kernel
def t126019 : CertTree := (.conflictDup 0 3 6 8)
theorem t126019_ok : checkTreeNode 12 85 12 [1,7,5,0,4,10,11,2,0,6,3] [] [] t126019 = true := by
  decide +kernel
def t126018 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t126018_ok : checkTreeNode 12 85 12 [1,7,5,11,4,10,0,2,0,6,3] [] [] t126018 = true := by
  decide +kernel
def t126017 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126017_ok : checkTreeNode 12 85 12 [1,7,5,0,4,10,0,2,0,6,3] [11] [] t126017 = true := by
  decide +kernel
def t126016 : CertTree := (.advance 4 6 t163621)
theorem t126016_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,9,2,0,7,3] [] [] t126016 = true := by
  dsimp only [t126016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163621_ok]
  decide +kernel
def t126015 : CertTree := (.conflictDup 3 6 8 11)
theorem t126015_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,0,2,11,7,3] [] [] t126015 = true := by
  decide +kernel
def t126014 : CertTree := (.conflictDup 3 5 6 8)
theorem t126014_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,11,2,0,7,3] [] [] t126014 = true := by
  decide +kernel
def t126013 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126013_ok : checkTreeNode 12 85 12 [1,5,11,9,4,8,0,2,0,7,3] [] [] t126013 = true := by
  decide +kernel
def t126012 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126012_ok : checkTreeNode 12 85 12 [1,5,0,9,4,8,0,2,0,7,3] [11] [] t126012 = true := by
  decide +kernel
def t126011 : CertTree := (.advance 4 6 t163620)
theorem t126011_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,0,2,11,7,3] [] [] t126011 = true := by
  dsimp only [t126011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163620_ok]
  decide +kernel
def t126010 : CertTree := (.advance 4 6 t163619)
theorem t126010_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,11,2,0,7,3] [] [] t126010 = true := by
  dsimp only [t126010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163619_ok]
  decide +kernel
def t126009 : CertTree := (.conflictDup 0 3 3 5)
theorem t126009_ok : checkTreeNode 12 85 12 [1,5,9,11,4,8,0,2,0,7,3] [] [] t126009 = true := by
  decide +kernel
def t126008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t126008_ok : checkTreeNode 12 85 12 [1,5,9,0,4,8,0,2,0,7,3] [11] [] t126008 = true := by
  decide +kernel
def t126007 : CertTree := (.advance 3 5 t163618)
theorem t126007_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,0,2,9,7,3] [] [] t126007 = true := by
  dsimp only [t126007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163618_ok]
  decide +kernel
def t126006 : CertTree := (.conflictDup 3 6 8 11)
theorem t126006_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,0,2,11,7,3] [] [] t126006 = true := by
  decide +kernel
def t126005 : CertTree := (.conflictDup 4 6 6 8)
theorem t126005_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,11,2,0,7,3] [] [] t126005 = true := by
  decide +kernel
def t126004 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t126004_ok : checkTreeNode 12 85 12 [1,5,11,8,4,9,0,2,0,7,3] [] [] t126004 = true := by
  decide +kernel
def t126003 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126003_ok : checkTreeNode 12 85 12 [1,5,0,8,4,9,0,2,0,7,3] [11] [] t126003 = true := by
  decide +kernel
def t126002 : CertTree := (.branch false t163614 [(3,t163615),(5,t163616),(8,t163617)])
theorem t126002_ok : checkTreeNode 12 85 12 [1,5,8,0,4,0,9,2,0,7,3] [] [] t126002 = true := by
  dsimp only [t126002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163614_ok,t163615_ok,t163616_ok,t163617_ok]
  decide +kernel
def t126001 : CertTree := (.conflictDup 6 8 9 11)
theorem t126001_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,11,2,7,10,3] [] [] t126001 = true := by
  decide +kernel
def t126000 : CertTree := (.advance 4 6 t163613)
theorem t126000_ok : checkTreeNode 12 85 12 [1,5,0,11,4,8,0,2,7,10,3] [] [] t126000 = true := by
  dsimp only [t126000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163613_ok]
  decide +kernel
def t125999 : CertTree := (.conflictDup 0 3 8 10)
theorem t125999_ok : checkTreeNode 12 85 12 [1,5,11,0,4,8,0,2,7,10,3] [] [] t125999 = true := by
  decide +kernel
def t125998 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t125998_ok : checkTreeNode 12 85 12 [1,5,0,0,4,8,0,2,7,10,3] [11] [] t125998 = true := by
  decide +kernel
def t125997 : CertTree := (.advance 4 6 t163612)
theorem t125997_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,0,2,7,11,3] [] [] t125997 = true := by
  dsimp only [t125997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163612_ok]
  decide +kernel
def t125996 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t125996_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,11,2,7,0,3] [] [] t125996 = true := by
  decide +kernel
def t125995 : CertTree := (.conflictDup 1 3 3 5)
theorem t125995_ok : checkTreeNode 12 85 12 [1,5,10,11,4,8,0,2,7,0,3] [] [] t125995 = true := by
  decide +kernel
def t125994 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t125994_ok : checkTreeNode 12 85 12 [1,5,10,0,4,8,0,2,7,0,3] [11] [] t125994 = true := by
  decide +kernel
def t125993 : CertTree := (.conflictDup 6 8 9 11)
theorem t125993_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,11,2,7,10,3] [] [] t125993 = true := by
  decide +kernel
def t125992 : CertTree := (.advance 3 5 t163611)
theorem t125992_ok : checkTreeNode 12 85 12 [1,5,0,8,4,11,0,2,7,10,3] [] [] t125992 = true := by
  dsimp only [t125992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163611_ok]
  decide +kernel
def t125991 : CertTree := (.conflictDup 0 3 8 10)
theorem t125991_ok : checkTreeNode 12 85 12 [1,5,11,8,4,0,0,2,7,10,3] [] [] t125991 = true := by
  decide +kernel
def t125990 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t125990_ok : checkTreeNode 12 85 12 [1,5,0,8,4,0,0,2,7,10,3] [11] [] t125990 = true := by
  decide +kernel
def t125989 : CertTree := (.branch false t163607 [(3,t163608),(5,t163609),(8,t163610)])
theorem t125989_ok : checkTreeNode 12 85 12 [1,5,10,0,4,0,7,2,0,8,3] [] [] t125989 = true := by
  dsimp only [t125989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163607_ok,t163608_ok,t163609_ok,t163610_ok]
  decide +kernel
def t125988 : CertTree := (.advance 9 11 t163606)
theorem t125988_ok : checkTreeNode 12 85 12 [1,5,0,0,4,7,0,2,8,9,3] [] [] t125988 = true := by
  dsimp only [t125988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163606_ok]
  decide +kernel
def t89029 : CertTree := (.conflictDup 1 3 7 9)
theorem t89029_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,0,2,10,6,3] [] [] t89029 = true := by
  decide +kernel
def t89028 : CertTree := (.conflictDup 1 3 6 8)
theorem t89028_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,10,2,0,6,3] [] [] t89028 = true := by
  decide +kernel
def t89027 : CertTree := (.branch false t126017 [(3,t126018),(6,t126019),(8,t126020)])
theorem t89027_ok : checkTreeNode 12 85 11 [1,7,5,0,4,10,0,2,0,6,3] [] [] t89027 = true := by
  dsimp only [t89027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126017_ok,t126018_ok,t126019_ok,t126020_ok]
  decide +kernel
def t89026 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t89026_ok : checkTreeNode 12 85 11 [1,7,5,10,4,0,0,2,0,6,3] [] [] t89026 = true := by
  decide +kernel
def t89025 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t89025_ok : checkTreeNode 12 85 11 [1,7,5,0,4,0,0,2,0,6,3] [10] [] t89025 = true := by
  decide +kernel
def t89024 : CertTree := (.advance 6 8 t126016)
theorem t89024_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,9,2,0,7,3] [] [] t89024 = true := by
  dsimp only [t89024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126016_ok]
  decide +kernel
def t89023 : CertTree := (.branch false t126012 [(2,t126013),(6,t126014),(8,t126015)])
theorem t89023_ok : checkTreeNode 12 85 11 [1,5,0,9,4,8,0,2,0,7,3] [] [] t89023 = true := by
  dsimp only [t89023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126012_ok,t126013_ok,t126014_ok,t126015_ok]
  decide +kernel
def t89022 : CertTree := (.branch false t126008 [(3,t126009),(6,t126010),(8,t126011)])
theorem t89022_ok : checkTreeNode 12 85 11 [1,5,9,0,4,8,0,2,0,7,3] [] [] t89022 = true := by
  dsimp only [t89022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126008_ok,t126009_ok,t126010_ok,t126011_ok]
  decide +kernel
def t89021 : CertTree := (.advance 7 9 t126007)
theorem t89021_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,0,2,9,7,3] [] [] t89021 = true := by
  dsimp only [t89021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126007_ok]
  decide +kernel
def t89020 : CertTree := (.branch false t126003 [(2,t126004),(6,t126005),(8,t126006)])
theorem t89020_ok : checkTreeNode 12 85 11 [1,5,0,8,4,9,0,2,0,7,3] [] [] t89020 = true := by
  dsimp only [t89020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126003_ok,t126004_ok,t126005_ok,t126006_ok]
  decide +kernel
def t89019 : CertTree := (.advance 6 8 t126002)
theorem t89019_ok : checkTreeNode 12 85 11 [1,5,8,0,4,0,9,2,0,7,3] [] [] t89019 = true := by
  dsimp only [t89019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126002_ok]
  decide +kernel
def t89018 : CertTree := (.branch false t125998 [(2,t125999),(3,t126000),(6,t126001)])
theorem t89018_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,2,7,10,3] [] [] t89018 = true := by
  dsimp only [t89018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125998_ok,t125999_ok,t126000_ok,t126001_ok]
  decide +kernel
def t89017 : CertTree := (.conflictDup 4 6 6 8)
theorem t89017_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,10,2,7,0,3] [] [] t89017 = true := by
  decide +kernel
def t89016 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0x5cb5245a904c839841ca2c518828c2)] [])
theorem t89016_ok : checkTreeNode 12 85 11 [1,5,0,10,4,8,0,2,7,0,3] [] [] t89016 = true := by
  decide +kernel
def t89015 : CertTree := (.branch false t125994 [(3,t125995),(6,t125996),(9,t125997)])
theorem t89015_ok : checkTreeNode 12 85 11 [1,5,10,0,4,8,0,2,7,0,3] [] [] t89015 = true := by
  dsimp only [t89015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125994_ok,t125995_ok,t125996_ok,t125997_ok]
  decide +kernel
def t89014 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t89014_ok : checkTreeNode 12 85 11 [1,5,0,0,4,8,0,2,7,0,3] [10] [] t89014 = true := by
  decide +kernel
def t89013 : CertTree := (.branch false t125990 [(2,t125991),(5,t125992),(6,t125993)])
theorem t89013_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,0,2,7,10,3] [] [] t89013 = true := by
  dsimp only [t89013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125990_ok,t125991_ok,t125992_ok,t125993_ok]
  decide +kernel
def t89012 : CertTree := (.conflictDup 3 5 6 8)
theorem t89012_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,10,2,7,0,3] [] [] t89012 = true := by
  decide +kernel
def t89011 : CertTree := (.dual 33 [(2,p 0xb96a48b520b92730939441c834618830c2),(1,p 0x5cb5245a904c839841ca2c518828c2)] [])
theorem t89011_ok : checkTreeNode 12 85 11 [1,5,0,8,4,10,0,2,7,0,3] [] [] t89011 = true := by
  decide +kernel
def t89010 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t89010_ok : checkTreeNode 12 85 11 [1,5,10,8,4,0,0,2,7,0,3] [] [] t89010 = true := by
  decide +kernel
def t89009 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t89009_ok : checkTreeNode 12 85 11 [1,5,0,8,4,0,0,2,7,0,3] [10] [] t89009 = true := by
  decide +kernel
def t89008 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89008_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,7,2,10,8,3] [] [] t89008 = true := by
  decide +kernel
def t89007 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t89007_ok : checkTreeNode 12 85 11 [1,5,0,0,4,10,7,2,0,8,3] [] [] t89007 = true := by
  decide +kernel
def t89006 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t89006_ok : checkTreeNode 12 85 11 [1,5,0,10,4,0,7,2,0,8,3] [] [] t89006 = true := by
  decide +kernel
def t89005 : CertTree := (.advance 9 11 t125989)
theorem t89005_ok : checkTreeNode 12 85 11 [1,5,10,0,4,0,7,2,0,8,3] [] [] t89005 = true := by
  dsimp only [t89005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125989_ok]
  decide +kernel
def t89004 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t89004_ok : checkTreeNode 12 85 11 [1,5,0,0,4,0,7,2,0,8,3] [10] [] t89004 = true := by
  decide +kernel
def t89003 : CertTree := (.advance 4 6 t125988)
theorem t89003_ok : checkTreeNode 12 85 11 [1,5,0,0,4,7,0,2,8,9,3] [] [] t89003 = true := by
  dsimp only [t89003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125988_ok]
  decide +kernel
def t89002 : CertTree := (.conflictDup 7 9 9 11)
theorem t89002_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,0,2,10,9,3] [] [] t89002 = true := by
  decide +kernel
def t89001 : CertTree := (.conflictDup 6 8 9 11)
theorem t89001_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,10,2,0,9,3] [] [] t89001 = true := by
  decide +kernel
def t89000 : CertTree := (.conflictDup 0 3 3 5)
theorem t89000_ok : checkTreeNode 12 85 11 [1,5,8,10,4,7,0,2,0,9,3] [] [] t89000 = true := by
  decide +kernel
def t88999 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t88999_ok : checkTreeNode 12 85 11 [1,5,8,0,4,7,0,2,0,9,3] [10] [] t88999 = true := by
  decide +kernel
def t52993 : CertTree := (.branch false t89025 [(3,t89026),(5,t89027),(6,t89028),(8,t89029)])
theorem t52993_ok : checkTreeNode 12 85 10 [1,7,5,0,4,0,0,2,0,6,3] [] [] t52993 = true := by
  dsimp only [t52993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89025_ok,t89026_ok,t89027_ok,t89028_ok,t89029_ok]
  decide +kernel
def t52992 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t52992_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,2,9,7,3] [] [] t52992 = true := by
  decide +kernel
def t52991 : CertTree := (.advance 9 11 t89024)
theorem t52991_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,9,2,0,7,3] [] [] t52991 = true := by
  dsimp only [t52991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89024_ok]
  decide +kernel
def t52990 : CertTree := (.advance 9 11 t89023)
theorem t52990_ok : checkTreeNode 12 85 10 [1,5,0,9,4,8,0,2,0,7,3] [] [] t52990 = true := by
  dsimp only [t52990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89023_ok]
  decide +kernel
def t52989 : CertTree := (.advance 9 11 t89022)
theorem t52989_ok : checkTreeNode 12 85 10 [1,5,9,0,4,8,0,2,0,7,3] [] [] t52989 = true := by
  dsimp only [t52989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89022_ok]
  decide +kernel
def t52988 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t52988_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,2,0,7,3] [9] [] t52988 = true := by
  decide +kernel
def t52987 : CertTree := (.advance 9 11 t89021)
theorem t52987_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,2,9,7,3] [] [] t52987 = true := by
  dsimp only [t52987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89021_ok]
  decide +kernel
def t52986 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t52986_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,9,2,0,7,3] [] [] t52986 = true := by
  decide +kernel
def t52985 : CertTree := (.advance 9 11 t89020)
theorem t52985_ok : checkTreeNode 12 85 10 [1,5,0,8,4,9,0,2,0,7,3] [] [] t52985 = true := by
  dsimp only [t52985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89020_ok]
  decide +kernel
def t52984 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t52984_ok : checkTreeNode 12 85 10 [1,5,9,8,4,0,0,2,0,7,3] [] [] t52984 = true := by
  decide +kernel
def t52983 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t52983_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,2,0,7,3] [9] [] t52983 = true := by
  decide +kernel
def t52982 : CertTree := (.dual 9 [(1,p 0x1344731468a41842082102),(1,p 0x113c63142908)] [])
theorem t52982_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,2,9,7,3] [] [] t52982 = true := by
  decide +kernel
def t52981 : CertTree := (.advance 9 11 t89019)
theorem t52981_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,9,2,0,7,3] [] [] t52981 = true := by
  dsimp only [t52981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89019_ok]
  decide +kernel
def t52980 : CertTree := (.conflictDup 1 3 4 6)
theorem t52980_ok : checkTreeNode 12 85 10 [1,5,8,0,4,9,0,2,0,7,3] [] [] t52980 = true := by
  decide +kernel
def t52979 : CertTree := (.conflictDup 1 3 3 5)
theorem t52979_ok : checkTreeNode 12 85 10 [1,5,8,9,4,0,0,2,0,7,3] [] [] t52979 = true := by
  decide +kernel
def t52978 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t52978_ok : checkTreeNode 12 85 10 [1,5,8,0,4,0,0,2,0,7,3] [9] [] t52978 = true := by
  decide +kernel
def t52977 : CertTree := (.branch false t89014 [(2,t89015),(3,t89016),(6,t89017),(9,t89018)])
theorem t52977_ok : checkTreeNode 12 85 10 [1,5,0,0,4,8,0,2,7,0,3] [] [] t52977 = true := by
  dsimp only [t52977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89014_ok,t89015_ok,t89016_ok,t89017_ok,t89018_ok]
  decide +kernel
def t52976 : CertTree := (.branch false t89009 [(2,t89010),(5,t89011),(6,t89012),(9,t89013)])
theorem t52976_ok : checkTreeNode 12 85 10 [1,5,0,8,4,0,0,2,7,0,3] [] [] t52976 = true := by
  dsimp only [t52976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89009_ok,t89010_ok,t89011_ok,t89012_ok,t89013_ok]
  decide +kernel
def t52975 : CertTree := (.branch false t89004 [(2,t89005),(3,t89006),(5,t89007),(8,t89008)])
theorem t52975_ok : checkTreeNode 12 85 10 [1,5,0,0,4,0,7,2,0,8,3] [] [] t52975 = true := by
  dsimp only [t52975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89004_ok,t89005_ok,t89006_ok,t89007_ok,t89008_ok]
  decide +kernel
def t52974 : CertTree := (.advance 7 9 t89003)
theorem t52974_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,0,2,8,9,3] [] [] t52974 = true := by
  dsimp only [t52974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89003_ok]
  decide +kernel
def t52973 : CertTree := (.conflictDup 4 6 6 8)
theorem t52973_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,9,2,8,0,3] [] [] t52973 = true := by
  decide +kernel
def t52972 : CertTree := (.dual 9998 [(278,p 0xb96a48b520b94730939441c834618830c2),(555,p 0xb96a48b520a92730939439c834618830c2),(3611,p 0x5294)] [])
theorem t52972_ok : checkTreeNode 12 85 10 [1,5,0,9,4,7,0,2,8,0,3] [] [] t52972 = true := by
  decide +kernel
def t52971 : CertTree := (.dual 10001 [(667,p 0xb96a48b520b92730939468c41852082902),(333,p 0xb96a48b520992730839468c41852082902),(2667,p 0x5294)] [])
theorem t52971_ok : checkTreeNode 12 85 10 [1,5,9,0,4,7,0,2,8,0,3] [] [] t52971 = true := by
  decide +kernel
def t52970 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t52970_ok : checkTreeNode 12 85 10 [1,5,0,0,4,7,0,2,8,0,3] [9] [] t52970 = true := by
  decide +kernel
def t52969 : CertTree := (.branch false t88999 [(3,t89000),(6,t89001),(8,t89002)])
theorem t52969_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,2,0,9,3] [] [] t52969 = true := by
  dsimp only [t52969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88999_ok,t89000_ok,t89001_ok,t89002_ok]
  decide +kernel
def t52968 : CertTree := (.conflictDup 4 6 7 9)
theorem t52968_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,2,9,0,3] [] [] t52968 = true := by
  decide +kernel
def t52967 : CertTree := (.conflictDup 4 6 6 8)
theorem t52967_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,9,2,0,0,3] [] [] t52967 = true := by
  decide +kernel
def t52966 : CertTree := (.conflictDup 1 3 3 5)
theorem t52966_ok : checkTreeNode 12 85 10 [1,5,8,9,4,7,0,2,0,0,3] [] [] t52966 = true := by
  decide +kernel
def t52965 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t52965_ok : checkTreeNode 12 85 10 [1,5,8,0,4,7,0,2,0,0,3] [9] [] t52965 = true := by
  decide +kernel
def t52964 : CertTree := (.conflictDup 7 9 9 11)
theorem t52964_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,2,9,8,3] [] [] t52964 = true := by
  decide +kernel
def t52963 : CertTree := (.conflictDup 6 8 9 11)
theorem t52963_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,9,2,0,8,3] [] [] t52963 = true := by
  decide +kernel
def t52962 : CertTree := (.conflictDup 0 3 4 6)
theorem t52962_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,0,2,0,8,3] [] [] t52962 = true := by
  decide +kernel
def t52961 : CertTree := (.conflictDup 0 3 3 5)
theorem t52961_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,0,2,0,8,3] [] [] t52961 = true := by
  decide +kernel
def t52960 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t52960_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,0,2,0,8,3] [9] [] t52960 = true := by
  decide +kernel
def t52959 : CertTree := (.conflictDup 1 3 9 11)
theorem t52959_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,2,0,9,3] [] [] t52959 = true := by
  decide +kernel
def t52958 : CertTree := (.dual 10001 [(417,p 0xb96a48b5205a8e4c831478c41852082902),(833,p 0xb96a48b5205a8e4c831458a41842082102)] [])
theorem t52958_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,2,9,0,3] [] [] t52958 = true := by
  decide +kernel
def t52957 : CertTree := (.conflictDup 0 3 4 6)
theorem t52957_ok : checkTreeNode 12 85 10 [1,5,7,0,4,9,8,2,0,0,3] [] [] t52957 = true := by
  decide +kernel
def t52956 : CertTree := (.conflictDup 0 3 3 5)
theorem t52956_ok : checkTreeNode 12 85 10 [1,5,7,9,4,0,8,2,0,0,3] [] [] t52956 = true := by
  decide +kernel
def t52955 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t52955_ok : checkTreeNode 12 85 10 [1,5,7,0,4,0,8,2,0,0,3] [9] [] t52955 = true := by
  decide +kernel
def t28089 : CertTree := (.dual 10000 [(122,p 0x1728e610728d1883122082),(488,p 0x1120e60e728d1883122082),(488,p 0x1120e60e728d10830e1882),(487,p 0x890730d10830e1882),(610,p 0x88e730910830e1882)] [])
theorem t28089_ok : checkTreeNode 12 85 9 [1,0,5,0,4,7,0,2,8,6,3] [] [] t28089 = true := by
  decide +kernel
def t28088 : CertTree := (.dual 10005 [(429,p 0x5cb4a05a4e2d2616929120831a3082),(238,p 0x5cb4a05a4e2d261692911883162882),(285,p 0x10840a1082),(1619,p 0xa1082)] [])
theorem t28088_ok : checkTreeNode 12 85 9 [1,0,5,0,4,7,8,2,0,6,3] [] [] t28088 = true := by
  decide +kernel
def t28087 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t28087_ok : checkTreeNode 12 85 9 [1,0,5,8,4,7,0,2,0,6,3] [] [] t28087 = true := by
  decide +kernel
def t28086 : CertTree := (.conflictDup 0 2 9 11)
theorem t28086_ok : checkTreeNode 12 85 9 [1,8,5,0,4,7,0,2,0,6,3] [] [] t28086 = true := by
  decide +kernel
def t28085 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t28085_ok : checkTreeNode 12 85 9 [1,0,5,0,4,7,0,2,0,6,3] [8] [] t28085 = true := by
  decide +kernel
def t28084 : CertTree := (.advance 9 11 t52993)
theorem t28084_ok : checkTreeNode 12 85 9 [1,7,5,0,4,0,0,2,0,6,3] [] [] t28084 = true := by
  dsimp only [t28084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52993_ok]
  decide +kernel
def t28083 : CertTree := (.conflictDup 7 9 9 11)
theorem t28083_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,2,8,7,3] [] [] t28083 = true := by
  decide +kernel
def t28082 : CertTree := (.conflictDup 6 8 9 11)
theorem t28082_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,2,0,7,3] [] [] t28082 = true := by
  decide +kernel
def t28081 : CertTree := (.branch false t52988 [(2,t52989),(3,t52990),(6,t52991),(8,t52992)])
theorem t28081_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,2,0,7,3] [] [] t28081 = true := by
  dsimp only [t28081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52988_ok,t52989_ok,t52990_ok,t52991_ok,t52992_ok]
  decide +kernel
def t28080 : CertTree := (.branch false t52983 [(2,t52984),(5,t52985),(6,t52986),(8,t52987)])
theorem t28080_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,2,0,7,3] [] [] t28080 = true := by
  dsimp only [t28080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52983_ok,t52984_ok,t52985_ok,t52986_ok,t52987_ok]
  decide +kernel
def t28079 : CertTree := (.branch false t52978 [(3,t52979),(5,t52980),(6,t52981),(8,t52982)])
theorem t28079_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,2,0,7,3] [] [] t28079 = true := by
  dsimp only [t28079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52978_ok,t52979_ok,t52980_ok,t52981_ok,t52982_ok]
  decide +kernel
def t28078 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t28078_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,2,0,7,3] [8] [] t28078 = true := by
  decide +kernel
def t28077 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t28077_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,2,7,8,3] [] [] t28077 = true := by
  decide +kernel
def t28076 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t28076_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,8,2,7,0,3] [] [] t28076 = true := by
  decide +kernel
def t28075 : CertTree := (.advance 7 9 t52977)
theorem t28075_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,0,2,7,0,3] [] [] t28075 = true := by
  dsimp only [t28075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52977_ok]
  decide +kernel
def t28074 : CertTree := (.advance 7 9 t52976)
theorem t28074_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,0,2,7,0,3] [] [] t28074 = true := by
  dsimp only [t28074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52976_ok]
  decide +kernel
def t28073 : CertTree := (.dual 20 [(2,p 0x172d4916a4154c831468a41852082902),(1,p 0x172d4916a4113463142908),(2,p 0x318c)] [])
theorem t28073_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,0,2,7,0,3] [] [] t28073 = true := by
  decide +kernel
def t28072 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t28072_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,0,2,7,0,3] [8] [] t28072 = true := by
  decide +kernel
def t28071 : CertTree := (.advance 6 8 t52975)
theorem t28071_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,2,0,8,3] [] [] t28071 = true := by
  dsimp only [t28071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52975_ok]
  decide +kernel
def t28070 : CertTree := (.dual 10 [(1,p 0x172d4916a40b51c992628f2c518828c2),(1,p 0xa52818c6),(1,p 0x5294)] [])
theorem t28070_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,2,8,0,3] [] [] t28070 = true := by
  decide +kernel
def t28069 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t28069_ok : checkTreeNode 12 85 9 [1,5,0,0,4,8,7,2,0,0,3] [] [] t28069 = true := by
  decide +kernel
def t28068 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t28068_ok : checkTreeNode 12 85 9 [1,5,0,8,4,0,7,2,0,0,3] [] [] t28068 = true := by
  decide +kernel
def t28067 : CertTree := (.dual 10000 [(545,p 0x175cb4a05a4e4c931488c41852082902),(364,p 0x175cb4a05a4e4c831468a41852082902),(182,p 0xba64a503c63142108),(2364,p 0x5294)] [])
theorem t28067_ok : checkTreeNode 12 85 9 [1,5,8,0,4,0,7,2,0,0,3] [] [] t28067 = true := by
  decide +kernel
def t28066 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28066_ok : checkTreeNode 12 85 9 [1,5,0,0,4,0,7,2,0,0,3] [8] [] t28066 = true := by
  decide +kernel
def t28065 : CertTree := (.conflictDup 4 6 9 11)
theorem t28065_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,2,0,8,3] [] [] t28065 = true := by
  decide +kernel
def t28064 : CertTree := (.branch false t52970 [(2,t52971),(3,t52972),(6,t52973),(9,t52974)])
theorem t28064_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,2,8,0,3] [] [] t28064 = true := by
  dsimp only [t28064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52970_ok,t52971_ok,t52972_ok,t52973_ok,t52974_ok]
  decide +kernel
def t28063 : CertTree := (.dual 10000 [(149,p 0x175cb4a05a4e2d261292913c618830c2),(299,p 0x175cb4a05a4e2d2612929134518828c2),(149,p 0x175cb4a05a4e292612929134518828c2),(1194,p 0x2e992940b1c318818c2)] [])
theorem t28063_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,8,2,0,0,3] [] [] t28063 = true := by
  decide +kernel
def t28062 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28062_ok : checkTreeNode 12 85 9 [1,5,0,8,4,7,0,2,0,0,3] [] [] t28062 = true := by
  decide +kernel
def t28061 : CertTree := (.branch false t52965 [(3,t52966),(6,t52967),(8,t52968),(9,t52969)])
theorem t28061_ok : checkTreeNode 12 85 9 [1,5,8,0,4,7,0,2,0,0,3] [] [] t28061 = true := by
  dsimp only [t28061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52965_ok,t52966_ok,t52967_ok,t52968_ok,t52969_ok]
  decide +kernel
def t28060 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t28060_ok : checkTreeNode 12 85 9 [1,5,0,0,4,7,0,2,0,0,3] [8] [] t28060 = true := by
  decide +kernel
def t28059 : CertTree := (.conflictDup 3 5 9 11)
theorem t28059_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,2,0,8,3] [] [] t28059 = true := by
  decide +kernel
def t28058 : CertTree := (.dual 9999 [(270,p 0x172d4916a4174c9314418834518828c2),(811,p 0x172d4916a41544831431882c518828c2),(1081,p 0xb528318c)] [])
theorem t28058_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,2,8,0,3] [] [] t28058 = true := by
  decide +kernel
def t28057 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t28057_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,8,2,0,0,3] [] [] t28057 = true := by
  decide +kernel
def t28056 : CertTree := (.dual 10001 [(645,p 0x175cb4a0b92730939441c834618830c2),(323,p 0x5d72d282641cc2c418820c2),(322,p 0xba64a50)] [])
theorem t28056_ok : checkTreeNode 12 85 9 [1,5,0,7,4,8,0,2,0,0,3] [] [] t28056 = true := by
  decide +kernel
def t28055 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t28055_ok : checkTreeNode 12 85 9 [1,5,8,7,4,0,0,2,0,0,3] [] [] t28055 = true := by
  decide +kernel
def t28054 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t28054_ok : checkTreeNode 12 85 9 [1,5,0,7,4,0,0,2,0,0,3] [8] [] t28054 = true := by
  decide +kernel
def t28053 : CertTree := (.branch false t52960 [(3,t52961),(5,t52962),(6,t52963),(8,t52964)])
theorem t28053_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,2,0,8,3] [] [] t28053 = true := by
  dsimp only [t28053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52960_ok,t52961_ok,t52962_ok,t52963_ok,t52964_ok]
  decide +kernel
def t28052 : CertTree := (.dual 40 [(2,p 0x172d4916a4154c831468a41852082902),(2,p 0x172d4916a41344831468a41852082902),(4,p 0xb94a4913463142108),(1,p 0x2d4a1a318a)] [])
theorem t28052_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,2,8,0,3] [] [] t28052 = true := by
  decide +kernel
def t28051 : CertTree := (.branch false t52955 [(3,t52956),(5,t52957),(8,t52958),(9,t52959)])
theorem t28051_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,8,2,0,0,3] [] [] t28051 = true := by
  dsimp only [t28051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52955_ok,t52956_ok,t52957_ok,t52958_ok,t52959_ok]
  decide +kernel
def t28050 : CertTree := (.conflictDup 1 3 4 6)
theorem t28050_ok : checkTreeNode 12 85 9 [1,5,7,0,4,8,0,2,0,0,3] [] [] t28050 = true := by
  decide +kernel
def t28049 : CertTree := (.conflictDup 1 3 3 5)
theorem t28049_ok : checkTreeNode 12 85 9 [1,5,7,8,4,0,0,2,0,0,3] [] [] t28049 = true := by
  decide +kernel
def t28048 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t28048_ok : checkTreeNode 12 85 9 [1,5,7,0,4,0,0,2,0,0,3] [8] [] t28048 = true := by
  decide +kernel
def t14168 : CertTree := (.conflictDup 7 9 9 11)
theorem t14168_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,0,2,7,6,3] [] [] t14168 = true := by
  decide +kernel
def t14167 : CertTree := (.conflictDup 6 8 9 11)
theorem t14167_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,7,2,0,6,3] [] [] t14167 = true := by
  decide +kernel
def t14166 : CertTree := (.branch false t28085 [(1,t28086),(3,t28087),(6,t28088),(8,t28089)])
theorem t14166_ok : checkTreeNode 12 85 8 [1,0,5,0,4,7,0,2,0,6,3] [] [] t14166 = true := by
  dsimp only [t14166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28085_ok,t28086_ok,t28087_ok,t28088_ok,t28089_ok]
  decide +kernel
def t14165 : CertTree := (.dual 8 [(1,p 0xb969415448314318818c3162882)] [])
theorem t14165_ok : checkTreeNode 12 85 8 [1,0,5,7,4,0,0,2,0,6,3] [] [] t14165 = true := by
  decide +kernel
def t14164 : CertTree := (.advance 0 2 t28084)
theorem t14164_ok : checkTreeNode 12 85 8 [1,7,5,0,4,0,0,2,0,6,3] [] [] t14164 = true := by
  dsimp only [t14164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28084_ok]
  decide +kernel
def t14163 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t14163_ok : checkTreeNode 12 85 8 [1,0,5,0,4,0,0,2,0,6,3] [7] [] t14163 = true := by
  decide +kernel
def t14162 : CertTree := (.conflictDup 4 6 9 11)
theorem t14162_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,2,0,7,3] [] [] t14162 = true := by
  decide +kernel
def t14161 : CertTree := (.dual 16 [(2,p 0x172d4916a41324e610728d1883122082),(1,p 0x172d490e1882)] [])
theorem t14161_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,2,7,0,3] [] [] t14161 = true := by
  decide +kernel
def t14160 : CertTree := (.dual 10005 [(278,p 0x175cb4a05a4e2d2612929120831e3882),(278,p 0xbae5a502d2714930f1883122082),(425,p 0xbae5250252712930910830e1882),(352,p 0xb92948910830e1882),(945,p 0x5a9410840a1082)] [])
theorem t14160_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,7,2,0,0,3] [] [] t14160 = true := by
  decide +kernel
def t14159 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t14159_ok : checkTreeNode 12 85 8 [1,0,5,7,4,6,0,2,0,0,3] [] [] t14159 = true := by
  decide +kernel
def t14158 : CertTree := (.dual 20 [(2,p 0x175cb4a0990730839468c41852082902),(3,p 0x174c94a041ce),(2,p 0x5294)] [])
theorem t14158_ok : checkTreeNode 12 85 8 [1,7,5,0,4,6,0,2,0,0,3] [] [] t14158 = true := by
  decide +kernel
def t14157 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t14157_ok : checkTreeNode 12 85 8 [1,0,5,0,4,6,0,2,0,0,3] [7] [] t14157 = true := by
  decide +kernel
def t14156 : CertTree := (.branch false t28078 [(2,t28079),(3,t28080),(5,t28081),(6,t28082),(8,t28083)])
theorem t14156_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,2,0,7,3] [] [] t14156 = true := by
  dsimp only [t14156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28078_ok,t28079_ok,t28080_ok,t28081_ok,t28082_ok,t28083_ok]
  decide +kernel
def t14155 : CertTree := (.branch false t28072 [(2,t28073),(3,t28074),(5,t28075),(6,t28076),(9,t28077)])
theorem t14155_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,2,7,0,3] [] [] t14155 = true := by
  dsimp only [t14155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28072_ok,t28073_ok,t28074_ok,t28075_ok,t28076_ok,t28077_ok]
  decide +kernel
def t14154 : CertTree := (.branch false t28066 [(2,t28067),(3,t28068),(5,t28069),(8,t28070),(9,t28071)])
theorem t14154_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,7,2,0,0,3] [] [] t14154 = true := by
  dsimp only [t14154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28066_ok,t28067_ok,t28068_ok,t28069_ok,t28070_ok,t28071_ok]
  decide +kernel
def t14153 : CertTree := (.branch false t28060 [(2,t28061),(3,t28062),(6,t28063),(8,t28064),(9,t28065)])
theorem t14153_ok : checkTreeNode 12 85 8 [1,5,0,0,4,7,0,2,0,0,3] [] [] t14153 = true := by
  dsimp only [t14153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28060_ok,t28061_ok,t28062_ok,t28063_ok,t28064_ok,t28065_ok]
  decide +kernel
def t14152 : CertTree := (.branch false t28054 [(2,t28055),(5,t28056),(6,t28057),(8,t28058),(9,t28059)])
theorem t14152_ok : checkTreeNode 12 85 8 [1,5,0,7,4,0,0,2,0,0,3] [] [] t14152 = true := by
  dsimp only [t14152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28054_ok,t28055_ok,t28056_ok,t28057_ok,t28058_ok,t28059_ok]
  decide +kernel
def t14151 : CertTree := (.branch false t28048 [(3,t28049),(5,t28050),(6,t28051),(8,t28052),(9,t28053)])
theorem t14151_ok : checkTreeNode 12 85 8 [1,5,7,0,4,0,0,2,0,0,3] [] [] t14151 = true := by
  dsimp only [t14151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28048_ok,t28049_ok,t28050_ok,t28051_ok,t28052_ok,t28053_ok]
  decide +kernel
def t14150 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t14150_ok : checkTreeNode 12 85 8 [1,5,0,0,4,0,0,2,0,0,3] [7] [] t14150 = true := by
  decide +kernel
def t6490 : CertTree := (.branch false t14163 [(1,t14164),(3,t14165),(5,t14166),(6,t14167),(8,t14168)])
theorem t6490_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,2,0,6,3] [] [] t6490 = true := by
  dsimp only [t6490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14163_ok,t14164_ok,t14165_ok,t14166_ok,t14167_ok,t14168_ok]
  decide +kernel
def t6489 : CertTree := (.dual 10003 [(179,p 0x2e5a922d482e992628d1883162882),(535,p 0x2e5a922d4826992628d1883162882),(715,p 0x2e5a922d482678c628b14830e1882),(357,p 0x2e52923cd18c50e1882)] [])
theorem t6489_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,2,6,0,3] [] [] t6489 = true := by
  decide +kernel
def t6488 : CertTree := (.dual 10000 [(909,p 0x2eb96940b49c992628f1883162882),(1364,p 0x2d4a0a1082)] [])
theorem t6488_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,6,2,0,0,3] [] [] t6488 = true := by
  decide +kernel
def t6487 : CertTree := (.branch false t14157 [(1,t14158),(3,t14159),(6,t14160),(8,t14161),(9,t14162)])
theorem t6487_ok : checkTreeNode 12 85 7 [1,0,5,0,4,6,0,2,0,0,3] [] [] t6487 = true := by
  dsimp only [t6487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14157_ok,t14158_ok,t14159_ok,t14160_ok,t14161_ok,t14162_ok]
  decide +kernel
def t6486 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t6486_ok : checkTreeNode 12 85 7 [1,0,5,6,4,0,0,2,0,0,3] [] [] t6486 = true := by
  decide +kernel
def t6485 : CertTree := (.dual 11 [(1,p 0x2eb96941344831468a41852082902),(2,p 0x2e99294113463142108),(1,p 0x5294)] [])
theorem t6485_ok : checkTreeNode 12 85 7 [1,6,5,0,4,0,0,2,0,0,3] [] [] t6485 = true := by
  decide +kernel
def t6484 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t6484_ok : checkTreeNode 12 85 7 [1,0,5,0,4,0,0,2,0,0,3] [6] [] t6484 = true := by
  decide +kernel
def t6483 : CertTree := (.branch false t14150 [(2,t14151),(3,t14152),(5,t14153),(6,t14154),(8,t14155),(9,t14156)])
theorem t6483_ok : checkTreeNode 12 85 7 [1,5,0,0,4,0,0,2,0,0,3] [] [] t6483 = true := by
  dsimp only [t6483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14150_ok,t14151_ok,t14152_ok,t14153_ok,t14154_ok,t14155_ok,t14156_ok]
  decide +kernel
def t2443 : CertTree := (.dual 100 [(5,p 0x5d72d282e99062883106962882),(4,p 0x5d72d282a89062873106962882),(2,p 0x5d72d282268c628631058e1882),(3,p 0xba64a5018c60a1082),(7,p 0x2d4a0a1082)] [])
theorem t2443_ok : checkTreeNode 12 85 6 [1,0,0,5,4,0,0,2,0,0,3] [] [] t2443 = true := by
  decide +kernel
def t2442 : CertTree := (.branch false t6484 [(1,t6485),(3,t6486),(5,t6487),(6,t6488),(8,t6489),(9,t6490)])
theorem t2442_ok : checkTreeNode 12 85 6 [1,0,5,0,4,0,0,2,0,0,3] [] [] t2442 = true := by
  dsimp only [t2442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6484_ok,t6485_ok,t6486_ok,t6487_ok,t6488_ok,t6489_ok,t6490_ok]
  decide +kernel
def t2441 : CertTree := (.advance 0 2 t6483)
theorem t2441_ok : checkTreeNode 12 85 6 [1,5,0,0,4,0,0,2,0,0,3] [] [] t2441 = true := by
  dsimp only [t2441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6483_ok]
  decide +kernel
end Pure12L85
