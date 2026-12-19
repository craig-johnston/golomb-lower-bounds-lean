import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210914 : CertTree := (.conflictDup 0 4 7 11)
theorem t210914_ok : checkTreeNode 12 85 17 [4,2,16,10,1,12,7,15,9,5,3] [] [] t210914 = true := by
  decide +kernel
def t210913 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210913_ok : checkTreeNode 12 85 17 [4,2,0,10,1,12,7,15,9,5,3] [16] [] t210913 = true := by
  decide +kernel
def t210173 : CertTree := (.branch false t210913 [(2,t210914)])
theorem t210173_ok : checkTreeNode 12 85 16 [4,2,0,10,1,12,7,15,9,5,3] [] [] t210173 = true := by
  dsimp only [t210173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210913_ok,t210914_ok]
  decide +kernel
def t210172 : CertTree := (.conflictDup 1 3 8 11)
theorem t210172_ok : checkTreeNode 12 85 16 [4,2,15,10,1,12,7,0,9,5,3] [] [] t210172 = true := by
  decide +kernel
def t210171 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210171_ok : checkTreeNode 12 85 16 [4,2,0,10,1,12,7,0,9,5,3] [15] [] t210171 = true := by
  decide +kernel
def t207909 : CertTree := (.conflictDup 5 7 7 10)
theorem t207909_ok : checkTreeNode 12 85 15 [4,2,0,12,1,9,14,7,11,5,3] [] [] t207909 = true := by
  decide +kernel
def t207908 : CertTree := (.conflictDup 1 3 8 10)
theorem t207908_ok : checkTreeNode 12 85 15 [4,2,14,12,1,9,0,7,11,5,3] [] [] t207908 = true := by
  decide +kernel
def t207907 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207907_ok : checkTreeNode 12 85 15 [4,2,0,12,1,9,0,7,11,5,3] [14] [] t207907 = true := by
  decide +kernel
def t207906 : CertTree := (.conflictDup 4 7 8 11)
theorem t207906_ok : checkTreeNode 12 85 15 [4,2,11,0,1,9,12,7,14,5,3] [] [] t207906 = true := by
  decide +kernel
def t207905 : CertTree := (.conflictDup 1 5 5 8)
theorem t207905_ok : checkTreeNode 12 85 15 [4,2,11,14,1,9,12,7,0,5,3] [] [] t207905 = true := by
  decide +kernel
def t207904 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207904_ok : checkTreeNode 12 85 15 [4,2,11,0,1,9,12,7,0,5,3] [14] [] t207904 = true := by
  decide +kernel
def t207903 : CertTree := (.branch false t210171 [(2,t210172),(7,t210173)])
theorem t207903_ok : checkTreeNode 12 85 15 [4,2,0,10,1,12,7,0,9,5,3] [] [] t207903 = true := by
  dsimp only [t207903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210171_ok,t210172_ok,t210173_ok]
  decide +kernel
def t201257 : CertTree := (.conflictDup 0 3 8 10)
theorem t201257_ok : checkTreeNode 12 85 14 [4,2,12,0,1,10,9,7,13,5,3] [] [] t201257 = true := by
  decide +kernel
def t201256 : CertTree := (.conflictDup 2 5 5 8)
theorem t201256_ok : checkTreeNode 12 85 14 [4,2,12,13,1,10,9,7,0,5,3] [] [] t201256 = true := by
  decide +kernel
def t201255 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201255_ok : checkTreeNode 12 85 14 [4,2,12,0,1,10,9,7,0,5,3] [13] [] t201255 = true := by
  decide +kernel
def t201254 : CertTree := (.branch false t207907 [(2,t207908),(6,t207909)])
theorem t201254_ok : checkTreeNode 12 85 14 [4,2,0,12,1,9,0,7,11,5,3] [] [] t201254 = true := by
  dsimp only [t201254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207907_ok,t207908_ok,t207909_ok]
  decide +kernel
def t201253 : CertTree := (.branch false t207904 [(3,t207905),(8,t207906)])
theorem t201253_ok : checkTreeNode 12 85 14 [4,2,11,0,1,9,12,7,0,5,3] [] [] t201253 = true := by
  dsimp only [t201253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207904_ok,t207905_ok,t207906_ok]
  decide +kernel
def t201252 : CertTree := (.advance 8 10 t207903)
theorem t201252_ok : checkTreeNode 12 85 14 [4,2,0,10,1,12,7,0,9,5,3] [] [] t201252 = true := by
  dsimp only [t201252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207903_ok]
  decide +kernel
def t185797 : CertTree := (.conflictDup 4 7 8 11)
theorem t185797_ok : checkTreeNode 12 85 13 [4,2,0,0,1,10,9,7,12,5,3] [] [] t185797 = true := by
  decide +kernel
def t185796 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t185796_ok : checkTreeNode 12 85 13 [4,2,0,12,1,10,9,7,0,5,3] [] [] t185796 = true := by
  decide +kernel
def t185795 : CertTree := (.branch false t201255 [(3,t201256),(8,t201257)])
theorem t185795_ok : checkTreeNode 12 85 13 [4,2,12,0,1,10,9,7,0,5,3] [] [] t185795 = true := by
  dsimp only [t185795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201255_ok,t201256_ok,t201257_ok]
  decide +kernel
def t185794 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185794_ok : checkTreeNode 12 85 13 [4,2,0,0,1,10,9,7,0,5,3] [12] [] t185794 = true := by
  decide +kernel
def t185793 : CertTree := (.conflictDup 6 8 8 11)
theorem t185793_ok : checkTreeNode 12 85 13 [4,2,0,0,1,9,12,7,11,5,3] [] [] t185793 = true := by
  decide +kernel
def t185792 : CertTree := (.advance 3 5 t201254)
theorem t185792_ok : checkTreeNode 12 85 13 [4,2,0,12,1,9,0,7,11,5,3] [] [] t185792 = true := by
  dsimp only [t185792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201254_ok]
  decide +kernel
def t185791 : CertTree := (.conflictDup 0 3 7 9)
theorem t185791_ok : checkTreeNode 12 85 13 [4,2,12,0,1,9,0,7,11,5,3] [] [] t185791 = true := by
  decide +kernel
def t185790 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185790_ok : checkTreeNode 12 85 13 [4,2,0,0,1,9,0,7,11,5,3] [12] [] t185790 = true := by
  decide +kernel
def t185789 : CertTree := (.conflictDup 5 7 8 11)
theorem t185789_ok : checkTreeNode 12 85 13 [4,2,0,0,1,9,11,7,12,5,3] [] [] t185789 = true := by
  decide +kernel
def t185788 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t185788_ok : checkTreeNode 12 85 13 [4,2,0,12,1,9,11,7,0,5,3] [] [] t185788 = true := by
  decide +kernel
def t185787 : CertTree := (.conflictDup 0 3 6 8)
theorem t185787_ok : checkTreeNode 12 85 13 [4,2,12,0,1,9,11,7,0,5,3] [] [] t185787 = true := by
  decide +kernel
def t185786 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185786_ok : checkTreeNode 12 85 13 [4,2,0,0,1,9,11,7,0,5,3] [12] [] t185786 = true := by
  decide +kernel
def t185785 : CertTree := (.conflictDup 0 3 8 10)
theorem t185785_ok : checkTreeNode 12 85 13 [4,2,11,0,1,9,0,7,12,5,3] [] [] t185785 = true := by
  decide +kernel
def t185784 : CertTree := (.advance 1 3 t201253)
theorem t185784_ok : checkTreeNode 12 85 13 [4,2,11,0,1,9,12,7,0,5,3] [] [] t185784 = true := by
  dsimp only [t185784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201253_ok]
  decide +kernel
def t185783 : CertTree := (.conflictDup 1 3 3 5)
theorem t185783_ok : checkTreeNode 12 85 13 [4,2,11,12,1,9,0,7,0,5,3] [] [] t185783 = true := by
  decide +kernel
def t185782 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185782_ok : checkTreeNode 12 85 13 [4,2,11,0,1,9,0,7,0,5,3] [12] [] t185782 = true := by
  decide +kernel
def t185781 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t185781_ok : checkTreeNode 12 85 13 [4,2,0,10,1,0,7,12,9,5,3] [] [] t185781 = true := by
  decide +kernel
def t185780 : CertTree := (.advance 4 6 t201252)
theorem t185780_ok : checkTreeNode 12 85 13 [4,2,0,10,1,12,7,0,9,5,3] [] [] t185780 = true := by
  dsimp only [t185780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201252_ok]
  decide +kernel
def t185779 : CertTree := (.conflictDup 1 3 8 10)
theorem t185779_ok : checkTreeNode 12 85 13 [4,2,12,10,1,0,7,0,9,5,3] [] [] t185779 = true := by
  decide +kernel
def t185778 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185778_ok : checkTreeNode 12 85 13 [4,2,0,10,1,0,7,0,9,5,3] [12] [] t185778 = true := by
  decide +kernel
def t185777 : CertTree := (.conflictDup 5 7 8 10)
theorem t185777_ok : checkTreeNode 12 85 13 [4,2,0,0,1,10,7,9,12,5,3] [] [] t185777 = true := by
  decide +kernel
def t185776 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t185776_ok : checkTreeNode 12 85 13 [4,2,0,12,1,10,7,9,0,5,3] [] [] t185776 = true := by
  decide +kernel
def t185775 : CertTree := (.conflictDup 0 3 4 7)
theorem t185775_ok : checkTreeNode 12 85 13 [4,2,12,0,1,10,7,9,0,5,3] [] [] t185775 = true := by
  decide +kernel
def t185774 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185774_ok : checkTreeNode 12 85 13 [4,2,0,0,1,10,7,9,0,5,3] [12] [] t185774 = true := by
  decide +kernel
def t185773 : CertTree := (.conflictDup 6 8 8 10)
theorem t185773_ok : checkTreeNode 12 85 13 [4,2,9,0,1,0,7,10,12,5,3] [] [] t185773 = true := by
  decide +kernel
def t185772 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t185772_ok : checkTreeNode 12 85 13 [4,2,9,0,1,12,7,10,0,5,3] [] [] t185772 = true := by
  decide +kernel
def t185771 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t185771_ok : checkTreeNode 12 85 13 [4,2,9,12,1,0,7,10,0,5,3] [] [] t185771 = true := by
  decide +kernel
def t185770 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t185770_ok : checkTreeNode 12 85 13 [4,2,9,0,1,0,7,10,0,5,3] [12] [] t185770 = true := by
  decide +kernel
def t156934 : CertTree := (.branch false t185794 [(2,t185795),(3,t185796),(8,t185797)])
theorem t156934_ok : checkTreeNode 12 85 12 [4,2,0,0,1,10,9,7,0,5,3] [] [] t156934 = true := by
  dsimp only [t156934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185794_ok,t185795_ok,t185796_ok,t185797_ok]
  decide +kernel
def t156933 : CertTree := (.branch false t185790 [(2,t185791),(3,t185792),(6,t185793)])
theorem t156933_ok : checkTreeNode 12 85 12 [4,2,0,0,1,9,0,7,11,5,3] [] [] t156933 = true := by
  dsimp only [t156933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185790_ok,t185791_ok,t185792_ok,t185793_ok]
  decide +kernel
def t156932 : CertTree := (.branch false t185786 [(2,t185787),(3,t185788),(8,t185789)])
theorem t156932_ok : checkTreeNode 12 85 12 [4,2,0,0,1,9,11,7,0,5,3] [] [] t156932 = true := by
  dsimp only [t156932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185786_ok,t185787_ok,t185788_ok,t185789_ok]
  decide +kernel
def t156931 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c834518828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t156931_ok : checkTreeNode 12 85 12 [4,2,0,11,1,9,0,7,0,5,3] [] [] t156931 = true := by
  decide +kernel
def t156930 : CertTree := (.branch false t185782 [(3,t185783),(6,t185784),(8,t185785)])
theorem t156930_ok : checkTreeNode 12 85 12 [4,2,11,0,1,9,0,7,0,5,3] [] [] t156930 = true := by
  dsimp only [t156930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185782_ok,t185783_ok,t185784_ok,t185785_ok]
  decide +kernel
def t156929 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t156929_ok : checkTreeNode 12 85 12 [4,2,0,0,1,9,0,7,0,5,3] [11] [] t156929 = true := by
  decide +kernel
def t156928 : CertTree := (.branch false t185778 [(2,t185779),(5,t185780),(7,t185781)])
theorem t156928_ok : checkTreeNode 12 85 12 [4,2,0,10,1,0,7,0,9,5,3] [] [] t156928 = true := by
  dsimp only [t156928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185778_ok,t185779_ok,t185780_ok,t185781_ok]
  decide +kernel
def t156927 : CertTree := (.branch false t185774 [(2,t185775),(3,t185776),(8,t185777)])
theorem t156927_ok : checkTreeNode 12 85 12 [4,2,0,0,1,10,7,9,0,5,3] [] [] t156927 = true := by
  dsimp only [t156927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185774_ok,t185775_ok,t185776_ok,t185777_ok]
  decide +kernel
def t156926 : CertTree := (.branch false t185770 [(3,t185771),(5,t185772),(8,t185773)])
theorem t156926_ok : checkTreeNode 12 85 12 [4,2,9,0,1,0,7,10,0,5,3] [] [] t156926 = true := by
  dsimp only [t156926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185770_ok,t185771_ok,t185772_ok,t185773_ok]
  decide +kernel
def t116974 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t116974_ok : checkTreeNode 12 85 11 [4,2,0,0,1,0,9,7,10,5,3] [] [] t116974 = true := by
  decide +kernel
def t116973 : CertTree := (.advance 4 6 t156934)
theorem t116973_ok : checkTreeNode 12 85 11 [4,2,0,0,1,10,9,7,0,5,3] [] [] t116973 = true := by
  dsimp only [t116973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156934_ok]
  decide +kernel
def t116972 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t116972_ok : checkTreeNode 12 85 11 [4,2,0,10,1,0,9,7,0,5,3] [] [] t116972 = true := by
  decide +kernel
def t116971 : CertTree := (.conflictDup 0 3 6 8)
theorem t116971_ok : checkTreeNode 12 85 11 [4,2,10,0,1,0,9,7,0,5,3] [] [] t116971 = true := by
  decide +kernel
def t116970 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116970_ok : checkTreeNode 12 85 11 [4,2,0,0,1,0,9,7,0,5,3] [10] [] t116970 = true := by
  decide +kernel
def t116969 : CertTree := (.branch false t156929 [(2,t156930),(3,t156931),(6,t156932),(8,t156933)])
theorem t116969_ok : checkTreeNode 12 85 11 [4,2,0,0,1,9,0,7,0,5,3] [] [] t116969 = true := by
  dsimp only [t116969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156929_ok,t156930_ok,t156931_ok,t156932_ok,t156933_ok]
  decide +kernel
def t116968 : CertTree := (.conflictDup 6 8 8 11)
theorem t116968_ok : checkTreeNode 12 85 11 [4,2,0,0,1,0,7,10,9,5,3] [] [] t116968 = true := by
  decide +kernel
def t116967 : CertTree := (.conflictDup 5 7 8 11)
theorem t116967_ok : checkTreeNode 12 85 11 [4,2,0,0,1,10,7,0,9,5,3] [] [] t116967 = true := by
  decide +kernel
def t116966 : CertTree := (.advance 3 5 t156928)
theorem t116966_ok : checkTreeNode 12 85 11 [4,2,0,10,1,0,7,0,9,5,3] [] [] t116966 = true := by
  dsimp only [t116966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156928_ok]
  decide +kernel
def t116965 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t116965_ok : checkTreeNode 12 85 11 [4,2,10,0,1,0,7,0,9,5,3] [] [] t116965 = true := by
  decide +kernel
def t116964 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t116964_ok : checkTreeNode 12 85 11 [4,2,0,0,1,0,7,0,9,5,3] [10] [] t116964 = true := by
  decide +kernel
def t116963 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t116963_ok : checkTreeNode 12 85 11 [4,2,0,0,1,0,7,9,10,5,3] [] [] t116963 = true := by
  decide +kernel
def t116962 : CertTree := (.advance 4 6 t156927)
theorem t116962_ok : checkTreeNode 12 85 11 [4,2,0,0,1,10,7,9,0,5,3] [] [] t116962 = true := by
  dsimp only [t116962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156927_ok]
  decide +kernel
def t116961 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t116961_ok : checkTreeNode 12 85 11 [4,2,0,10,1,0,7,9,0,5,3] [] [] t116961 = true := by
  decide +kernel
def t116960 : CertTree := (.conflictDup 0 3 6 8)
theorem t116960_ok : checkTreeNode 12 85 11 [4,2,10,0,1,0,7,9,0,5,3] [] [] t116960 = true := by
  decide +kernel
def t116959 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116959_ok : checkTreeNode 12 85 11 [4,2,0,0,1,0,7,9,0,5,3] [10] [] t116959 = true := by
  decide +kernel
def t116958 : CertTree := (.conflictDup 0 3 8 10)
theorem t116958_ok : checkTreeNode 12 85 11 [4,2,9,0,1,0,7,0,10,5,3] [] [] t116958 = true := by
  decide +kernel
def t116957 : CertTree := (.advance 1 3 t156926)
theorem t116957_ok : checkTreeNode 12 85 11 [4,2,9,0,1,0,7,10,0,5,3] [] [] t116957 = true := by
  dsimp only [t116957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156926_ok]
  decide +kernel
def t116956 : CertTree := (.conflictDup 1 3 4 6)
theorem t116956_ok : checkTreeNode 12 85 11 [4,2,9,0,1,10,7,0,0,5,3] [] [] t116956 = true := by
  decide +kernel
def t116955 : CertTree := (.conflictDup 1 3 3 5)
theorem t116955_ok : checkTreeNode 12 85 11 [4,2,9,10,1,0,7,0,0,5,3] [] [] t116955 = true := by
  decide +kernel
def t116954 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t116954_ok : checkTreeNode 12 85 11 [4,2,9,0,1,0,7,0,0,5,3] [10] [] t116954 = true := by
  decide +kernel
def t77961 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t77961_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,0,7,9,5,3] [] [] t77961 = true := by
  decide +kernel
def t77960 : CertTree := (.branch false t116970 [(2,t116971),(3,t116972),(5,t116973),(8,t116974)])
theorem t77960_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,9,7,0,5,3] [] [] t77960 = true := by
  dsimp only [t77960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116970_ok,t116971_ok,t116972_ok,t116973_ok,t116974_ok]
  decide +kernel
def t77959 : CertTree := (.advance 4 6 t116969)
theorem t77959_ok : checkTreeNode 12 85 10 [4,2,0,0,1,9,0,7,0,5,3] [] [] t77959 = true := by
  dsimp only [t77959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116969_ok]
  decide +kernel
def t77958 : CertTree := (.dual 10002 [(968,p 0xb969417448314398834518828c2),(322,p 0xa92940f34631418c6),(323,p 0x25291a318a)] [])
theorem t77958_ok : checkTreeNode 12 85 10 [4,2,0,9,1,0,0,7,0,5,3] [] [] t77958 = true := by
  decide +kernel
def t77957 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x94a479a318a)] [])
theorem t77957_ok : checkTreeNode 12 85 10 [4,2,9,0,1,0,0,7,0,5,3] [] [] t77957 = true := by
  decide +kernel
def t77956 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t77956_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,0,7,0,5,3] [9] [] t77956 = true := by
  decide +kernel
def t77955 : CertTree := (.branch false t116964 [(2,t116965),(3,t116966),(5,t116967),(7,t116968)])
theorem t77955_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,7,0,9,5,3] [] [] t77955 = true := by
  dsimp only [t77955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116964_ok,t116965_ok,t116966_ok,t116967_ok,t116968_ok]
  decide +kernel
def t77954 : CertTree := (.branch false t116959 [(2,t116960),(3,t116961),(5,t116962),(8,t116963)])
theorem t77954_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,7,9,0,5,3] [] [] t77954 = true := by
  dsimp only [t77954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116959_ok,t116960_ok,t116961_ok,t116962_ok,t116963_ok]
  decide +kernel
def t77953 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t77953_ok : checkTreeNode 12 85 10 [4,2,0,0,1,9,7,0,0,5,3] [] [] t77953 = true := by
  decide +kernel
def t77952 : CertTree := (.dual 10003 [(256,p 0xbae5a0e448314398834518828c2),(513,p 0xbae520e448314398834518828c2),(257,p 0xbae520e44831439882c518828c2),(512,p 0x1521081a318a),(513,p 0x4a52)] [])
theorem t77952_ok : checkTreeNode 12 85 10 [4,2,0,9,1,0,7,0,0,5,3] [] [] t77952 = true := by
  decide +kernel
def t77951 : CertTree := (.branch false t116954 [(3,t116955),(5,t116956),(7,t116957),(8,t116958)])
theorem t77951_ok : checkTreeNode 12 85 10 [4,2,9,0,1,0,7,0,0,5,3] [] [] t77951 = true := by
  dsimp only [t77951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116954_ok,t116955_ok,t116956_ok,t116957_ok,t116958_ok]
  decide +kernel
def t77950 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77950_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,7,0,0,5,3] [9] [] t77950 = true := by
  decide +kernel
def t77949 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t77949_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,8,9,5,7,3] [] [] t77949 = true := by
  decide +kernel
def t77948 : CertTree := (.conflictDup 4 6 9 11)
theorem t77948_ok : checkTreeNode 12 85 10 [4,2,0,0,1,9,8,0,5,7,3] [] [] t77948 = true := by
  decide +kernel
def t77947 : CertTree := (.conflictDup 3 5 9 11)
theorem t77947_ok : checkTreeNode 12 85 10 [4,2,0,9,1,0,8,0,5,7,3] [] [] t77947 = true := by
  decide +kernel
def t77946 : CertTree := (.conflictDup 0 3 8 11)
theorem t77946_ok : checkTreeNode 12 85 10 [4,2,9,0,1,0,8,0,5,7,3] [] [] t77946 = true := by
  decide +kernel
def t77945 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t77945_ok : checkTreeNode 12 85 10 [4,2,0,0,1,0,8,0,5,7,3] [9] [] t77945 = true := by
  decide +kernel
def t42299 : CertTree := (.branch false t77956 [(2,t77957),(3,t77958),(5,t77959),(6,t77960),(8,t77961)])
theorem t42299_ok : checkTreeNode 12 85 9 [4,2,0,0,1,0,0,7,0,5,3] [] [] t42299 = true := by
  dsimp only [t42299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77956_ok,t77957_ok,t77958_ok,t77959_ok,t77960_ok,t77961_ok]
  decide +kernel
def t42298 : CertTree := (.branch false t77950 [(2,t77951),(3,t77952),(5,t77953),(7,t77954),(8,t77955)])
theorem t42298_ok : checkTreeNode 12 85 9 [4,2,0,0,1,0,7,0,0,5,3] [] [] t42298 = true := by
  dsimp only [t42298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77950_ok,t77951_ok,t77952_ok,t77953_ok,t77954_ok,t77955_ok]
  decide +kernel
def t42297 : CertTree := (.dual 9999 [(714,p 0x2e992628f34618828c2),(715,p 0x2268c628b1c318818c2)] [])
theorem t42297_ok : checkTreeNode 12 85 9 [4,2,0,0,1,0,0,8,5,7,3] [] [] t42297 = true := by
  decide +kernel
def t42296 : CertTree := (.branch false t77945 [(2,t77946),(3,t77947),(5,t77948),(7,t77949)])
theorem t42296_ok : checkTreeNode 12 85 9 [4,2,0,0,1,0,8,0,5,7,3] [] [] t42296 = true := by
  dsimp only [t42296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77945_ok,t77946_ok,t77947_ok,t77948_ok,t77949_ok]
  decide +kernel
def t42295 : CertTree := (.dual 16 [(2,p 0x5511ce60e728d1c318818c2),(2,p 0x4cf1ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x131ce71618c6)] [])
theorem t42295_ok : checkTreeNode 12 85 9 [4,2,0,0,1,8,0,0,5,7,3] [] [] t42295 = true := by
  decide +kernel
def t42294 : CertTree := (.dual 20 [(1,p 0x5d5448314398834618828c2),(1,p 0x5d33c731431882c518828c2),(5,p 0x89e318c)] [])
theorem t42294_ok : checkTreeNode 12 85 9 [4,2,0,8,1,0,0,0,5,7,3] [] [] t42294 = true := by
  decide +kernel
def t42293 : CertTree := (.conflictDup 1 3 9 11)
theorem t42293_ok : checkTreeNode 12 85 9 [4,2,8,0,1,0,0,0,5,7,3] [] [] t42293 = true := by
  decide +kernel
def t42292 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t42292_ok : checkTreeNode 12 85 9 [4,2,0,0,1,0,0,0,5,7,3] [8] [] t42292 = true := by
  decide +kernel
def t21109 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4),(1,p 0x39ce)] [])
theorem t21109_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,0,0,7,5,3] [] [] t21109 = true := by
  decide +kernel
def t21108 : CertTree := (.advance 9 11 t42299)
theorem t21108_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,0,7,0,5,3] [] [] t21108 = true := by
  dsimp only [t21108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42299_ok]
  decide +kernel
def t21107 : CertTree := (.advance 9 11 t42298)
theorem t21107_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,7,0,0,5,3] [] [] t21107 = true := by
  dsimp only [t21107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42298_ok]
  decide +kernel
def t21106 : CertTree := (.conflictDup 4 6 9 11)
theorem t21106_ok : checkTreeNode 12 85 8 [4,2,0,0,1,7,0,0,0,5,3] [] [] t21106 = true := by
  decide +kernel
def t21105 : CertTree := (.conflictDup 3 5 9 11)
theorem t21105_ok : checkTreeNode 12 85 8 [4,2,0,7,1,0,0,0,0,5,3] [] [] t21105 = true := by
  decide +kernel
def t21104 : CertTree := (.dual 8 [(1,p 0x175513c731458a41852082102),(1,p 0x4d13c63182108),(2,p 0x2689e318c),(1,p 0x89e318c)] [])
theorem t21104_ok : checkTreeNode 12 85 8 [4,2,7,0,1,0,0,0,0,5,3] [] [] t21104 = true := by
  decide +kernel
def t21103 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21103_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,0,0,0,5,3] [7] [] t21103 = true := by
  decide +kernel
def t21102 : CertTree := (.branch false t42292 [(2,t42293),(3,t42294),(5,t42295),(6,t42296),(7,t42297)])
theorem t21102_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,0,0,5,7,3] [] [] t21102 = true := by
  dsimp only [t21102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42292_ok,t42293_ok,t42294_ok,t42295_ok,t42296_ok,t42297_ok]
  decide +kernel
def t21101 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t21101_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,0,7,5,0,3] [] [] t21101 = true := by
  decide +kernel
def t21100 : CertTree := (.dual 10000 [(833,p 0x2e5a925ca41c890628f2c518828c2),(834,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t21100_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,7,0,5,0,3] [] [] t21100 = true := by
  decide +kernel
def t21099 : CertTree := (.dual 16 [(1,p 0x2e5a925d724e612728f34618828c2),(1,p 0x172d492678e730b1c318818c2),(1,p 0xb96a4933c739858e18c4)] [])
theorem t21099_ok : checkTreeNode 12 85 8 [4,2,0,0,1,7,0,0,5,0,3] [] [] t21099 = true := by
  decide +kernel
def t21098 : CertTree := (.dual 10003 [(577,p 0x2e5a925d74c8314398834518828c2),(449,p 0x2e5a925d33c731439882c518828c2),(192,p 0x2e5a924cf34631418c6),(577,p 0x1729492279a318a),(192,p 0xa52839ce)] [])
theorem t21098_ok : checkTreeNode 12 85 8 [4,2,0,7,1,0,0,0,5,0,3] [] [] t21098 = true := by
  decide +kernel
def t21097 : CertTree := (.dual 10001 [(222,p 0x2e5a925d544831468c41852082902),(222,p 0x2e5a925d544831468a41852082902),(223,p 0x2e5a925d344831468a41852082902),(222,p 0x2e5a925d33c731468a41852082902),(889,p 0x2e5a924d13c73142908),(222,p 0x1729492279a318a)] [])
theorem t21097_ok : checkTreeNode 12 85 8 [4,2,7,0,1,0,0,0,5,0,3] [] [] t21097 = true := by
  decide +kernel
def t21096 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t21096_ok : checkTreeNode 12 85 8 [4,2,0,0,1,0,0,0,5,0,3] [7] [] t21096 = true := by
  decide +kernel
def t10028 : CertTree := (.branch false t21103 [(2,t21104),(3,t21105),(5,t21106),(6,t21107),(7,t21108),(8,t21109)])
theorem t10028_ok : checkTreeNode 12 85 7 [4,2,0,0,1,0,0,0,0,5,3] [] [] t10028 = true := by
  dsimp only [t10028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21103_ok,t21104_ok,t21105_ok,t21106_ok,t21107_ok,t21108_ok,t21109_ok]
  decide +kernel
def t10027 : CertTree := (.branch false t21096 [(2,t21097),(3,t21098),(5,t21099),(6,t21100),(7,t21101),(9,t21102)])
theorem t10027_ok : checkTreeNode 12 85 7 [4,2,0,0,1,0,0,0,5,0,3] [] [] t10027 = true := by
  dsimp only [t10027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21096_ok,t21097_ok,t21098_ok,t21099_ok,t21100_ok,t21101_ok,t21102_ok]
  decide +kernel
def t4036 : CertTree := (.dual 10002 [(488,p 0x175d320c51e68a310b),(488,p 0x1344f18c5163863107),(731,p 0x133cd18c5163863107),(488,p 0x113cd18c5163863107),(1220,p 0x44f18c6084205)] [])
theorem t4036_ok : checkTreeNode 12 85 6 [0,2,0,0,1,0,0,0,5,4,3] [] [] t4036 = true := by
  decide +kernel
def t4035 : CertTree := (.dual 7 [(1,p 0x2e5a504d120c51a58a3107)] [])
theorem t4035_ok : checkTreeNode 12 85 6 [0,2,0,0,1,0,0,5,0,4,3] [] [] t4035 = true := by
  decide +kernel
def t4034 : CertTree := (.dual 10000 [(286,p 0x2eb96839320c51e58a310b),(285,p 0x2eb94839120c51e58a310b),(286,p 0x2eb94839120c51e58a3109),(286,p 0x2e890838f1cc5163863107),(571,p 0x2e890838f18c5163863107),(1715,p 0x5)] [])
theorem t4034_ok : checkTreeNode 12 85 6 [0,2,0,0,1,0,5,0,0,4,3] [] [] t4034 = true := by
  decide +kernel
def t4033 : CertTree := (.dual 9998 [(68,p 0x2ebae59cc2ce52278e310d),(206,p 0x2ebae59cc2ce52268c310d),(68,p 0x2ebae59cc28e52268c310d),(480,p 0x2eba241cc1ce51a58a3107),(342,p 0x2e99e39cc1ce51a3863107),(685,p 0x4d11ce7123863105),(2055,p 0x5)] [])
theorem t4033_ok : checkTreeNode 12 85 6 [0,2,0,0,1,5,0,0,0,4,3] [] [] t4033 = true := by
  decide +kernel
def t4032 : CertTree := (.dual 10004 [(146,p 0x2ebaeb90628831078e310d),(631,p 0x2ebaa88e628731058a3109),(485,p 0x2eba288e62863104883109),(49,p 0xa4a478e6305),(97,p 0xa4a478c6305),(4369,p 0x3)] [])
theorem t4032_ok : checkTreeNode 12 85 6 [0,2,0,5,1,0,0,0,0,4,3] [] [] t4032 = true := by
  decide +kernel
def t4031 : CertTree := (.conflictDup 1 3 9 11)
theorem t4031_ok : checkTreeNode 12 85 6 [0,2,5,0,1,0,0,0,0,4,3] [] [] t4031 = true := by
  decide +kernel
def t4030 : CertTree := (.conflictDup 0 2 9 11)
theorem t4030_ok : checkTreeNode 12 85 6 [5,2,0,0,1,0,0,0,0,4,3] [] [] t4030 = true := by
  decide +kernel
def t4029 : CertTree := (.dual 48 [(2,p 0x5d75d320c51e68a310b),(1,p 0x5d74d11cc51a5883109),(2,p 0x5d74511cc51a4883109),(3,p 0x5d144f18c5163863107),(1,p 0x44f18c6084205),(15,p 0x3)] [])
theorem t4029_ok : checkTreeNode 12 85 6 [0,2,0,0,1,0,0,0,0,4,3] [5] [] t4029 = true := by
  decide +kernel
def t4028 : CertTree := (.advance 0 2 t10028)
theorem t4028_ok : checkTreeNode 12 85 6 [4,2,0,0,1,0,0,0,0,5,3] [] [] t4028 = true := by
  dsimp only [t4028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10028_ok]
  decide +kernel
def t4027 : CertTree := (.advance 0 2 t10027)
theorem t4027_ok : checkTreeNode 12 85 6 [4,2,0,0,1,0,0,0,5,0,3] [] [] t4027 = true := by
  dsimp only [t4027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10027_ok]
  decide +kernel
def t4026 : CertTree := (.dual 10003 [(1429,p 0x5d72d2826890628d2c518818c2),(1428,p 0x5294)] [])
theorem t4026_ok : checkTreeNode 12 85 6 [4,2,0,0,1,0,0,5,0,0,3] [] [] t4026 = true := by
  decide +kernel
def t4025 : CertTree := (.dual 10000 [(833,p 0x5d75cb41c890628f2c518828c2),(834,p 0x5d744841c78e628b1c318818c2)] [])
theorem t4025_ok : checkTreeNode 12 85 6 [4,2,0,0,1,0,5,0,0,0,3] [] [] t4025 = true := by
  decide +kernel
def t4024 : CertTree := (.conflictDup 0 2 4 6)
theorem t4024_ok : checkTreeNode 12 85 6 [4,2,0,0,1,5,0,0,0,0,3] [] [] t4024 = true := by
  decide +kernel
def t4023 : CertTree := (.conflictDup 0 2 3 5)
theorem t4023_ok : checkTreeNode 12 85 6 [4,2,0,5,1,0,0,0,0,0,3] [] [] t4023 = true := by
  decide +kernel
def t4022 : CertTree := (.dual 10001 [(909,p 0x5d75d344831468a41852082902),(455,p 0x175d344f1cc5162906),(909,p 0x2e9a279a318a),(454,p 0x2e9a239ce),(455,p 0x94a439ce)] [])
theorem t4022_ok : checkTreeNode 12 85 6 [4,2,5,0,1,0,0,0,0,0,3] [] [] t4022 = true := by
  decide +kernel
def t4021 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t4021_ok : checkTreeNode 12 85 6 [4,2,0,0,1,0,0,0,0,0,3] [5] [] t4021 = true := by
  decide +kernel
def t1357 : CertTree := (.branch false t4029 [(0,t4030),(2,t4031),(3,t4032),(5,t4033),(6,t4034),(7,t4035),(8,t4036)])
theorem t1357_ok : checkTreeNode 12 85 5 [0,2,0,0,1,0,0,0,0,4,3] [] [] t1357 = true := by
  dsimp only [t1357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4029_ok,t4030_ok,t4031_ok,t4032_ok,t4033_ok,t4034_ok,t4035_ok,t4036_ok]
  decide +kernel
def t1356 : CertTree := (.dual 10003 [(93,p 0xb96a4975d324c51e68a310b),(561,p 0xb96a4975d320c51e68a310b),(94,p 0xb96a4975d320c51e58a310b),(327,p 0xb96a4933cf1cc5163863107),(514,p 0xb96a4933cd18c5163863107),(93,p 0xb96a48f3463145863185),(94,p 0x1729490e7385),(3271,p 0x3)] [])
theorem t1356_ok : checkTreeNode 12 85 5 [0,2,0,0,1,0,0,0,4,0,3] [] [] t1356 = true := by
  decide +kernel
def t1355 : CertTree := (.dual 10003 [(1429,p 0xbae5a504d120c51a58a3107),(1428,p 0x14a503)] [])
theorem t1355_ok : checkTreeNode 12 85 5 [0,2,0,0,1,0,0,4,0,0,3] [] [] t1355 = true := by
  decide +kernel
def t1354 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51e58a310b),(834,p 0xbae890838f1cc5163863107)] [])
theorem t1354_ok : checkTreeNode 12 85 5 [0,2,0,0,1,0,4,0,0,0,3] [] [] t1354 = true := by
  decide +kernel
def t1353 : CertTree := (.dual 10003 [(179,p 0xbaebae49cc24e51e68c310d),(357,p 0xbaebaa49cc24e51e68c310d),(893,p 0xbae9a239cc1ce51a3863107),(178,p 0x5d74cf1ce6163863107),(179,p 0x174c84203863105),(714,p 0x2d4a108405)] [])
theorem t1353_ok : checkTreeNode 12 85 5 [0,2,0,0,1,4,0,0,0,0,3] [] [] t1353 = true := by
  decide +kernel
def t1352 : CertTree := (.dual 9999 [(217,p 0xbaebae990628831068c310d),(218,p 0xbaebae990628731068a310b),(579,p 0xbaebaa78e628731058a310b),(145,p 0x175d33cd18c50c6205),(145,p 0x175d13cd18c50c6205),(508,p 0x2d4a2278c6305),(145,p 0xb52878c6305)] [])
theorem t1352_ok : checkTreeNode 12 85 5 [0,2,0,4,1,0,0,0,0,0,3] [] [] t1352 = true := by
  decide +kernel
def t1351 : CertTree := (.dual 9999 [(686,p 0xbaebae990628f18830a410b),(98,p 0xbae9a278e628b14830a410b),(98,p 0xbae9a268c628b1083084107),(1275,p 0x174d13cd18c5084207),(588,p 0xba688e7387),(196,p 0x3)] [])
theorem t1351_ok : checkTreeNode 12 85 5 [0,2,4,0,1,0,0,0,0,0,3] [] [] t1351 = true := by
  decide +kernel
def t1350 : CertTree := (.branch false t4021 [(2,t4022),(3,t4023),(5,t4024),(6,t4025),(7,t4026),(8,t4027),(9,t4028)])
theorem t1350_ok : checkTreeNode 12 85 5 [4,2,0,0,1,0,0,0,0,0,3] [] [] t1350 = true := by
  dsimp only [t1350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4021_ok,t4022_ok,t4023_ok,t4024_ok,t4025_ok,t4026_ok,t4027_ok,t4028_ok]
  decide +kernel
def t1349 : CertTree := (.dual 48 [(2,p 0x175d75d320c51e68a310b),(1,p 0x175d74d11cc51a5883109),(2,p 0x175d74511cc51a4883109),(3,p 0x175d144f18c5163863107),(1,p 0x5a9444f18c6084205),(15,p 0x3)] [])
theorem t1349_ok : checkTreeNode 12 85 5 [0,2,0,0,1,0,0,0,0,0,3] [4] [] t1349 = true := by
  decide +kernel
def t331 : CertTree := (.dual 48 [(2,p 0x5cb5a8baeba6418a3cd2cb),(1,p 0x5cb5a8bae9a2398a34b249),(2,p 0x5cb5a8bae8a2398a349249),(3,p 0x5cb5a8ba289e318a2c71c7),(1,p 0xb96b5113c63182108145),(15,p 0x16b583)] [])
theorem t331_ok : checkTreeNode 12 85 4 [0,0,0,0,1,0,0,0,0,2,0] [3] [] t331 = true := by
  decide +kernel
def t330 : CertTree := (.branch false t1349 [(0,t1350),(2,t1351),(3,t1352),(5,t1353),(6,t1354),(7,t1355),(8,t1356),(9,t1357)])
theorem t330_ok : checkTreeNode 12 85 4 [0,2,0,0,1,0,0,0,0,0,3] [] [] t330 = true := by
  dsimp only [t330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1349_ok,t1350_ok,t1351_ok,t1352_ok,t1353_ok,t1354_ok,t1355_ok,t1356_ok,t1357_ok]
  decide +kernel
end Pure12L85
