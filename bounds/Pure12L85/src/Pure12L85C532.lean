import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t164249 : CertTree := (.conflictDup 1 3 8 10)
theorem t164249_ok : checkTreeNode 12 85 13 [1,3,11,0,5,8,10,6,12,2,7] [] [] t164249 = true := by
  decide +kernel
def t164248 : CertTree := (.conflictDup 2 4 4 7)
theorem t164248_ok : checkTreeNode 12 85 13 [1,3,11,12,5,8,10,6,0,2,7] [] [] t164248 = true := by
  decide +kernel
def t164247 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t164247_ok : checkTreeNode 12 85 13 [1,3,11,0,5,8,10,6,0,2,7] [12] [] t164247 = true := by
  decide +kernel
def t164246 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t164246_ok : checkTreeNode 12 85 13 [1,3,0,11,5,0,6,12,8,2,7] [] [] t164246 = true := by
  decide +kernel
def t164245 : CertTree := (.conflictDup 4 6 8 11)
theorem t164245_ok : checkTreeNode 12 85 13 [1,3,0,11,5,12,6,0,8,2,7] [] [] t164245 = true := by
  decide +kernel
def t164244 : CertTree := (.conflictDup 0 3 3 5)
theorem t164244_ok : checkTreeNode 12 85 13 [1,3,12,11,5,0,6,0,8,2,7] [] [] t164244 = true := by
  decide +kernel
def t164243 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164243_ok : checkTreeNode 12 85 13 [1,3,0,11,5,0,6,0,8,2,7] [12] [] t164243 = true := by
  decide +kernel
def t164242 : CertTree := (.conflictDup 4 7 8 11)
theorem t164242_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,10,8,12,2,7] [] [] t164242 = true := by
  decide +kernel
def t164241 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t164241_ok : checkTreeNode 12 85 13 [1,3,0,12,5,6,10,8,0,2,7] [] [] t164241 = true := by
  decide +kernel
def t164240 : CertTree := (.conflictDup 0 3 5 7)
theorem t164240_ok : checkTreeNode 12 85 13 [1,3,12,0,5,6,10,8,0,2,7] [] [] t164240 = true := by
  decide +kernel
def t164239 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t164239_ok : checkTreeNode 12 85 13 [1,3,0,0,5,6,10,8,0,2,7] [12] [] t164239 = true := by
  decide +kernel
def t164238 : CertTree := (.conflictDup 3 6 8 11)
theorem t164238_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,0,8,12,2,7] [] [] t164238 = true := by
  decide +kernel
def t164237 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t164237_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,12,8,0,2,7] [] [] t164237 = true := by
  decide +kernel
def t164236 : CertTree := (.conflictDup 1 3 3 5)
theorem t164236_ok : checkTreeNode 12 85 13 [1,3,12,10,5,6,0,8,0,2,7] [] [] t164236 = true := by
  decide +kernel
def t164235 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164235_ok : checkTreeNode 12 85 13 [1,3,0,10,5,6,0,8,0,2,7] [12] [] t164235 = true := by
  decide +kernel
def t126925 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t126925_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,8,6,11,2,7] [] [] t126925 = true := by
  decide +kernel
def t126924 : CertTree := (.dual 10000 [(833,p 0x5cb4a0524e2c518828c2),(417,p 0x5cb4a0524e24418820c2)] [])
theorem t126924_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,8,6,0,2,7] [] [] t126924 = true := by
  decide +kernel
def t126923 : CertTree := (.conflictDup 1 3 6 8)
theorem t126923_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,8,6,0,2,7] [] [] t126923 = true := by
  decide +kernel
def t126922 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126922_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,8,6,0,2,7] [11] [] t126922 = true := by
  decide +kernel
def t126921 : CertTree := (.conflictDup 4 6 8 10)
theorem t126921_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,10,6,11,2,7] [] [] t126921 = true := by
  decide +kernel
def t126920 : CertTree := (.conflictDup 3 5 6 8)
theorem t126920_ok : checkTreeNode 12 85 12 [1,3,0,11,5,8,10,6,0,2,7] [] [] t126920 = true := by
  decide +kernel
def t126919 : CertTree := (.branch false t164247 [(3,t164248),(8,t164249)])
theorem t126919_ok : checkTreeNode 12 85 12 [1,3,11,0,5,8,10,6,0,2,7] [] [] t126919 = true := by
  dsimp only [t126919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164247_ok,t164248_ok,t164249_ok]
  decide +kernel
def t126918 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126918_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,10,6,0,2,7] [11] [] t126918 = true := by
  decide +kernel
def t126917 : CertTree := (.conflictDup 4 6 8 10)
theorem t126917_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,0,6,11,2,7] [] [] t126917 = true := by
  decide +kernel
def t126916 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t126916_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,11,6,0,2,7] [] [] t126916 = true := by
  decide +kernel
def t126915 : CertTree := (.conflictDup 0 3 3 5)
theorem t126915_ok : checkTreeNode 12 85 12 [1,3,11,10,5,8,0,6,0,2,7] [] [] t126915 = true := by
  decide +kernel
def t126914 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t126914_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,0,6,0,2,7] [11] [] t126914 = true := by
  decide +kernel
def t126913 : CertTree := (.conflictDup 6 8 8 11)
theorem t126913_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,6,11,8,2,7] [] [] t126913 = true := by
  decide +kernel
def t126912 : CertTree := (.conflictDup 5 7 8 11)
theorem t126912_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,6,0,8,2,7] [] [] t126912 = true := by
  decide +kernel
def t126911 : CertTree := (.branch false t164243 [(2,t164244),(5,t164245),(7,t164246)])
theorem t126911_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,6,0,8,2,7] [] [] t126911 = true := by
  dsimp only [t126911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164243_ok,t164244_ok,t164245_ok,t164246_ok]
  decide +kernel
def t126910 : CertTree := (.dual 10003 [(667,p 0x2e5a0e44731468a41852082902),(2000,p 0x22420e3c63142908)] [])
theorem t126910_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,6,0,8,2,7] [] [] t126910 = true := by
  decide +kernel
def t126909 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t126909_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,6,0,8,2,7] [11] [] t126909 = true := by
  decide +kernel
def t126908 : CertTree := (.conflictDup 4 7 7 10)
theorem t126908_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,6,8,11,2,7] [] [] t126908 = true := by
  decide +kernel
def t126907 : CertTree := (.conflictDup 3 5 5 7)
theorem t126907_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,6,8,0,2,7] [] [] t126907 = true := by
  decide +kernel
def t126906 : CertTree := (.conflictDup 1 3 6 8)
theorem t126906_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,6,8,0,2,7] [] [] t126906 = true := by
  decide +kernel
def t126905 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126905_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,6,8,0,2,7] [11] [] t126905 = true := by
  decide +kernel
def t126904 : CertTree := (.conflictDup 4 6 8 10)
theorem t126904_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,6,10,11,2,7] [] [] t126904 = true := by
  decide +kernel
def t126903 : CertTree := (.conflictDup 3 5 6 8)
theorem t126903_ok : checkTreeNode 12 85 12 [1,3,0,11,5,8,6,10,0,2,7] [] [] t126903 = true := by
  decide +kernel
def t126902 : CertTree := (.conflictDup 1 3 5 7)
theorem t126902_ok : checkTreeNode 12 85 12 [1,3,11,0,5,8,6,10,0,2,7] [] [] t126902 = true := by
  decide +kernel
def t126901 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t126901_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,6,10,0,2,7] [11] [] t126901 = true := by
  decide +kernel
def t126900 : CertTree := (.conflictDup 4 6 8 10)
theorem t126900_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,0,11,2,7] [] [] t126900 = true := by
  decide +kernel
def t126899 : CertTree := (.dual 16 [(1,p 0x172d2816938b498524a3c618830c2),(1,p 0x52521c318818c2)] [])
theorem t126899_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,11,0,2,7] [] [] t126899 = true := by
  decide +kernel
def t126898 : CertTree := (.conflictDup 1 3 5 7)
theorem t126898_ok : checkTreeNode 12 85 12 [1,3,11,10,5,8,6,0,0,2,7] [] [] t126898 = true := by
  decide +kernel
def t126897 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t126897_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,0,0,2,7] [11] [] t126897 = true := by
  decide +kernel
def t126896 : CertTree := (.branch false t164239 [(2,t164240),(3,t164241),(8,t164242)])
theorem t126896_ok : checkTreeNode 12 85 12 [1,3,0,0,5,6,10,8,0,2,7] [] [] t126896 = true := by
  dsimp only [t126896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164239_ok,t164240_ok,t164241_ok,t164242_ok]
  decide +kernel
def t126895 : CertTree := (.branch false t164235 [(2,t164236),(6,t164237),(8,t164238)])
theorem t126895_ok : checkTreeNode 12 85 12 [1,3,0,10,5,6,0,8,0,2,7] [] [] t126895 = true := by
  dsimp only [t126895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164235_ok,t164236_ok,t164237_ok,t164238_ok]
  decide +kernel
def t90067 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90067_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,6,10,2,7] [] [] t90067 = true := by
  decide +kernel
def t90066 : CertTree := (.branch false t126922 [(2,t126923),(3,t126924),(8,t126925)])
theorem t90066_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,8,6,0,2,7] [] [] t90066 = true := by
  dsimp only [t90066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126922_ok,t126923_ok,t126924_ok,t126925_ok]
  decide +kernel
def t90065 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t90065_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,8,6,0,2,7] [] [] t90065 = true := by
  decide +kernel
def t90064 : CertTree := (.conflictDup 0 3 6 8)
theorem t90064_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,8,6,0,2,7] [] [] t90064 = true := by
  decide +kernel
def t90063 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90063_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,8,6,0,2,7] [10] [] t90063 = true := by
  decide +kernel
def t90062 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t90062_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,0,6,10,2,7] [] [] t90062 = true := by
  decide +kernel
def t90061 : CertTree := (.branch false t126918 [(2,t126919),(3,t126920),(8,t126921)])
theorem t90061_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,10,6,0,2,7] [] [] t90061 = true := by
  dsimp only [t90061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126918_ok,t126919_ok,t126920_ok,t126921_ok]
  decide +kernel
def t90060 : CertTree := (.branch false t126914 [(2,t126915),(6,t126916),(8,t126917)])
theorem t90060_ok : checkTreeNode 12 85 11 [1,3,0,10,5,8,0,6,0,2,7] [] [] t90060 = true := by
  dsimp only [t90060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126914_ok,t126915_ok,t126916_ok,t126917_ok]
  decide +kernel
def t90059 : CertTree := (.conflictDup 1 3 4 6)
theorem t90059_ok : checkTreeNode 12 85 11 [1,3,10,0,5,8,0,6,0,2,7] [] [] t90059 = true := by
  decide +kernel
def t90058 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90058_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,0,6,0,2,7] [10] [] t90058 = true := by
  decide +kernel
def t90057 : CertTree := (.branch false t126909 [(2,t126910),(3,t126911),(5,t126912),(7,t126913)])
theorem t90057_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,0,8,2,7] [] [] t90057 = true := by
  dsimp only [t90057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126909_ok,t126910_ok,t126911_ok,t126912_ok,t126913_ok]
  decide +kernel
def t90056 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90056_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,8,10,2,7] [] [] t90056 = true := by
  decide +kernel
def t90055 : CertTree := (.branch false t126905 [(2,t126906),(3,t126907),(8,t126908)])
theorem t90055_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,6,8,0,2,7] [] [] t90055 = true := by
  dsimp only [t90055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126905_ok,t126906_ok,t126907_ok,t126908_ok]
  decide +kernel
def t90054 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t90054_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,6,8,0,2,7] [] [] t90054 = true := by
  decide +kernel
def t90053 : CertTree := (.conflictDup 0 3 6 8)
theorem t90053_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,6,8,0,2,7] [] [] t90053 = true := by
  decide +kernel
def t90052 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90052_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,8,0,2,7] [10] [] t90052 = true := by
  decide +kernel
def t90051 : CertTree := (.conflictDup 4 7 8 11)
theorem t90051_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,0,10,2,7] [] [] t90051 = true := by
  decide +kernel
def t90050 : CertTree := (.branch false t126901 [(2,t126902),(3,t126903),(8,t126904)])
theorem t90050_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,10,0,2,7] [] [] t90050 = true := by
  dsimp only [t90050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126901_ok,t126902_ok,t126903_ok,t126904_ok]
  decide +kernel
def t90049 : CertTree := (.branch false t126897 [(2,t126898),(7,t126899),(8,t126900)])
theorem t90049_ok : checkTreeNode 12 85 11 [1,3,0,10,5,8,6,0,0,2,7] [] [] t90049 = true := by
  dsimp only [t90049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126897_ok,t126898_ok,t126899_ok,t126900_ok]
  decide +kernel
def t90048 : CertTree := (.conflictDup 0 3 5 7)
theorem t90048_ok : checkTreeNode 12 85 11 [1,3,10,0,5,8,6,0,0,2,7] [] [] t90048 = true := by
  decide +kernel
def t90047 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90047_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,0,0,2,7] [10] [] t90047 = true := by
  decide +kernel
def t90046 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t90046_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,8,10,2,7] [] [] t90046 = true := by
  decide +kernel
def t90045 : CertTree := (.advance 4 6 t126896)
theorem t90045_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,10,8,0,2,7] [] [] t90045 = true := by
  dsimp only [t90045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126896_ok]
  decide +kernel
def t90044 : CertTree := (.advance 4 6 t126895)
theorem t90044_ok : checkTreeNode 12 85 11 [1,3,0,10,5,6,0,8,0,2,7] [] [] t90044 = true := by
  dsimp only [t90044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126895_ok]
  decide +kernel
def t90043 : CertTree := (.dual 2 [(1,p 0x14948739c2108),(1,p 0x739c2108)] [])
theorem t90043_ok : checkTreeNode 12 85 11 [1,3,10,0,5,6,0,8,0,2,7] [] [] t90043 = true := by
  decide +kernel
def t90042 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90042_ok : checkTreeNode 12 85 11 [1,3,0,0,5,6,0,8,0,2,7] [10] [] t90042 = true := by
  decide +kernel
def t54292 : CertTree := (.branch false t90063 [(2,t90064),(3,t90065),(5,t90066),(8,t90067)])
theorem t54292_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,8,6,0,2,7] [] [] t54292 = true := by
  dsimp only [t54292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90063_ok,t90064_ok,t90065_ok,t90066_ok,t90067_ok]
  decide +kernel
def t54291 : CertTree := (.branch false t90058 [(2,t90059),(3,t90060),(6,t90061),(8,t90062)])
theorem t54291_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,0,6,0,2,7] [] [] t54291 = true := by
  dsimp only [t54291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90058_ok,t90059_ok,t90060_ok,t90061_ok,t90062_ok]
  decide +kernel
def t54290 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54290_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,6,9,2,8] [] [] t54290 = true := by
  decide +kernel
def t54289 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e29261492913c618830c2),(351,p 0xb94940b1c318818c2),(702,p 0x14948b1c318818c2)] [])
theorem t54289_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,9,6,0,2,8] [] [] t54289 = true := by
  decide +kernel
def t54288 : CertTree := (.dual 20 [(2,p 0x5cb4a0a92730839439c834518828c2),(1,p 0x5252)] [])
theorem t54288_ok : checkTreeNode 12 85 10 [1,3,0,9,5,7,0,6,0,2,8] [] [] t54288 = true := by
  decide +kernel
def t54287 : CertTree := (.conflictDup 1 3 4 6)
theorem t54287_ok : checkTreeNode 12 85 10 [1,3,9,0,5,7,0,6,0,2,8] [] [] t54287 = true := by
  decide +kernel
def t54286 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54286_ok : checkTreeNode 12 85 10 [1,3,0,0,5,7,0,6,0,2,8] [9] [] t54286 = true := by
  decide +kernel
def t54285 : CertTree := (.advance 8 10 t90057)
theorem t54285_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,0,8,2,7] [] [] t54285 = true := by
  dsimp only [t54285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90057_ok]
  decide +kernel
def t54284 : CertTree := (.branch false t90052 [(2,t90053),(3,t90054),(5,t90055),(8,t90056)])
theorem t54284_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,8,0,2,7] [] [] t54284 = true := by
  dsimp only [t54284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90052_ok,t90053_ok,t90054_ok,t90055_ok,t90056_ok]
  decide +kernel
def t54283 : CertTree := (.branch false t90047 [(2,t90048),(3,t90049),(7,t90050),(8,t90051)])
theorem t54283_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,6,0,0,2,7] [] [] t54283 = true := by
  dsimp only [t54283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90047_ok,t90048_ok,t90049_ok,t90050_ok,t90051_ok]
  decide +kernel
def t54282 : CertTree := (.branch false t90042 [(2,t90043),(3,t90044),(6,t90045),(8,t90046)])
theorem t54282_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,8,0,2,7] [] [] t54282 = true := by
  dsimp only [t54282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90042_ok,t90043_ok,t90044_ok,t90045_ok,t90046_ok]
  decide +kernel
def t54281 : CertTree := (.conflictDup 4 6 8 10)
theorem t54281_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,7,9,2,8] [] [] t54281 = true := by
  decide +kernel
def t54280 : CertTree := (.dual 9997 [(526,p 0x5cb4a05a4e29261492913c618830c2),(351,p 0xb94940b1c318818c2),(702,p 0x14948b1c318818c2)] [])
theorem t54280_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,9,7,0,2,8] [] [] t54280 = true := by
  decide +kernel
def t54279 : CertTree := (.dual 20 [(2,p 0x5cb4a0a92730839439c834518828c2),(1,p 0x5252)] [])
theorem t54279_ok : checkTreeNode 12 85 10 [1,3,0,9,5,6,0,7,0,2,8] [] [] t54279 = true := by
  decide +kernel
def t54278 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839468a41852082902),(1,p 0x14948739c2108),(1,p 0x39ce)] [])
theorem t54278_ok : checkTreeNode 12 85 10 [1,3,9,0,5,6,0,7,0,2,8] [] [] t54278 = true := by
  decide +kernel
def t54277 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t54277_ok : checkTreeNode 12 85 10 [1,3,0,0,5,6,0,7,0,2,8] [9] [] t54277 = true := by
  decide +kernel
def t28952 : CertTree := (.dual 4 [(1,p 0x2678c628d24318818c2)] [])
theorem t28952_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,6,8,2,7] [] [] t28952 = true := by
  decide +kernel
def t28951 : CertTree := (.advance 9 11 t54292)
theorem t28951_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,8,6,0,2,7] [] [] t28951 = true := by
  dsimp only [t28951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54292_ok]
  decide +kernel
def t28950 : CertTree := (.advance 9 11 t54291)
theorem t28950_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,0,6,0,2,7] [] [] t28950 = true := by
  dsimp only [t28950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54291_ok]
  decide +kernel
def t28949 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t28949_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,0,6,0,2,7] [] [] t28949 = true := by
  decide +kernel
def t28948 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x94a479a318a)] [])
theorem t28948_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,0,6,0,2,7] [] [] t28948 = true := by
  decide +kernel
def t28947 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t28947_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,6,0,2,7] [8] [] t28947 = true := by
  decide +kernel
def t28946 : CertTree := (.branch false t54286 [(2,t54287),(3,t54288),(6,t54289),(8,t54290)])
theorem t28946_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,6,0,2,8] [] [] t28946 = true := by
  dsimp only [t28946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54286_ok,t54287_ok,t54288_ok,t54289_ok,t54290_ok]
  decide +kernel
def t28945 : CertTree := (.dual 48 [(2,p 0x2e5ad42d6916b41724e610728f34518828c2),(1,p 0x2e5ad42d6916b41320e60e728d2c418820c2),(2,p 0x2e5ad42d6916b41120e60e728d24418820c2),(3,p 0xb96b50b5a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28945_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,6,8,2,0] [] [] t28945 = true := by
  decide +kernel
def t28944 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a502d2712930f34518828c2),(1,p 0xb96b5172d2812938d2c418820c2),(2,p 0x5cb5a8b96940d24418820c2),(3,p 0x172d6a16948b1c318818c2),(1,p 0x5cb5a82108),(15,p 0x5ad6)] [])
theorem t28944_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,8,6,0,2,0] [] [] t28944 = true := by
  decide +kernel
def t28943 : CertTree := (.dual 10003 [(455,p 0x172d6a2e5a5054839841ca2c518820c2),(454,p 0x172d6a2e5a504c839841ca2c518820c2),(455,p 0x172d6a2e5a504c839841ca24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t28943_ok : checkTreeNode 12 85 9 [1,3,0,8,5,7,0,6,0,2,0] [] [] t28943 = true := by
  decide +kernel
def t28942 : CertTree := (.conflictDup 0 3 4 6)
theorem t28942_ok : checkTreeNode 12 85 9 [1,3,8,0,5,7,0,6,0,2,0] [] [] t28942 = true := by
  decide +kernel
def t28941 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e610728f34518828c2),(1,p 0x5cb5a8b96941320e60e728d2c418820c2),(2,p 0x5cb5a8b96941120e60e728d24418820c2),(3,p 0xb96b50b4a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28941_ok : checkTreeNode 12 85 9 [1,3,0,0,5,7,0,6,0,2,0] [8] [] t28941 = true := by
  decide +kernel
def t28940 : CertTree := (.advance 9 11 t54285)
theorem t28940_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,0,8,2,7] [] [] t28940 = true := by
  dsimp only [t28940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54285_ok]
  decide +kernel
def t28939 : CertTree := (.advance 9 11 t54284)
theorem t28939_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,8,0,2,7] [] [] t28939 = true := by
  dsimp only [t28939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54284_ok]
  decide +kernel
def t28938 : CertTree := (.advance 9 11 t54283)
theorem t28938_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,6,0,0,2,7] [] [] t28938 = true := by
  dsimp only [t28938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54283_ok]
  decide +kernel
def t28937 : CertTree := (.dual 9 [(1,p 0xbae520e44831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t28937_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,6,0,0,2,7] [] [] t28937 = true := by
  decide +kernel
def t28936 : CertTree := (.dual 16 [(1,p 0xbae520e44731468a41852082902),(3,p 0xaa2420e3c63142908),(1,p 0x2a89083863182108)] [])
theorem t28936_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,6,0,0,2,7] [] [] t28936 = true := by
  decide +kernel
def t28935 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t28935_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,0,0,2,7] [8] [] t28935 = true := by
  decide +kernel
def t28934 : CertTree := (.dual 1 [(1,p 0x111ce71218c6)] [])
theorem t28934_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,0,8,2,7] [] [] t28934 = true := by
  decide +kernel
def t28933 : CertTree := (.advance 9 11 t54282)
theorem t28933_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,8,0,2,7] [] [] t28933 = true := by
  dsimp only [t28933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54282_ok]
  decide +kernel
def t28932 : CertTree := (.dual 10006 [(455,p 0xbae5a0e2d061482913c618830c2),(454,p 0x2e890838d1c318818c2),(455,p 0x2e890838b1c318818c2),(454,p 0x2a890838b1c318818c2)] [])
theorem t28932_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,8,0,0,2,7] [] [] t28932 = true := by
  decide +kernel
def t28931 : CertTree := (.dual 9997 [(833,p 0xbaea92730839439c834618830c2),(1250,p 0xaa239ce),(417,p 0x2239ce)] [])
theorem t28931_ok : checkTreeNode 12 85 9 [1,3,0,8,5,6,0,0,0,2,7] [] [] t28931 = true := by
  decide +kernel
def t28930 : CertTree := (.conflictDup 1 3 4 6)
theorem t28930_ok : checkTreeNode 12 85 9 [1,3,8,0,5,6,0,0,0,2,7] [] [] t28930 = true := by
  decide +kernel
def t28929 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t28929_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,0,0,2,7] [8] [] t28929 = true := by
  decide +kernel
def t28928 : CertTree := (.branch false t54277 [(2,t54278),(3,t54279),(6,t54280),(8,t54281)])
theorem t28928_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,7,0,2,8] [] [] t28928 = true := by
  dsimp only [t28928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54277_ok,t54278_ok,t54279_ok,t54280_ok,t54281_ok]
  decide +kernel
def t28927 : CertTree := (.dual 48 [(2,p 0x2e5ad42d6916b41724e610728f34518828c2),(1,p 0x2e5ad42d6916b41320e60e728d2c418820c2),(2,p 0x2e5ad42d6916b41120e60e728d24418820c2),(3,p 0xb96b50b5a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28927_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,7,8,2,0] [] [] t28927 = true := by
  decide +kernel
def t28926 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a502d2712930f34518828c2),(1,p 0xb96b5172d2812938d2c418820c2),(2,p 0x5cb5a8b96940d24418820c2),(3,p 0x172d6a16948b1c318818c2),(1,p 0x5cb5a82108),(15,p 0x5ad6)] [])
theorem t28926_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,8,7,0,2,0] [] [] t28926 = true := by
  decide +kernel
def t28925 : CertTree := (.dual 10003 [(455,p 0x172d6a2e5a5054839841ca2c518820c2),(454,p 0x172d6a2e5a504c839841ca2c518820c2),(455,p 0x172d6a2e5a504c839841ca24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t28925_ok : checkTreeNode 12 85 9 [1,3,0,8,5,6,0,7,0,2,0] [] [] t28925 = true := by
  decide +kernel
def t28924 : CertTree := (.conflictDup 1 3 4 6)
theorem t28924_ok : checkTreeNode 12 85 9 [1,3,8,0,5,6,0,7,0,2,0] [] [] t28924 = true := by
  decide +kernel
def t28923 : CertTree := (.dual 48 [(2,p 0x5cb5a8b96941724e610728f34518828c2),(1,p 0x5cb5a8b96941320e60e728d2c418820c2),(2,p 0x5cb5a8b96941120e60e728d24418820c2),(3,p 0xb96b50b4a488e730b1c318818c2),(1,p 0xb96b50739c2108),(15,p 0x5ad6)] [])
theorem t28923_ok : checkTreeNode 12 85 9 [1,3,0,0,5,6,0,7,0,2,0] [8] [] t28923 = true := by
  decide +kernel
def t14695 : CertTree := (.branch false t28947 [(2,t28948),(3,t28949),(5,t28950),(6,t28951),(8,t28952)])
theorem t14695_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,6,0,2,7] [] [] t14695 = true := by
  dsimp only [t14695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28947_ok,t28948_ok,t28949_ok,t28950_ok,t28951_ok,t28952_ok]
  decide +kernel
def t14694 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d682e990628f34518828c2),(1,p 0x5cb5a85ad22d682688e628d2c418820c2),(2,p 0x5cb5a85ad22d682288e628d24418820c2),(3,p 0x2e5ad42d692278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t14694_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,6,7,2,0] [] [] t14694 = true := by
  decide +kernel
def t14693 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14693_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,7,6,0,2,0] [] [] t14693 = true := by
  decide +kernel
def t14692 : CertTree := (.branch false t28941 [(2,t28942),(3,t28943),(6,t28944),(8,t28945),(10,t28946)])
theorem t14692_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,0,6,0,2,0] [] [] t14692 = true := by
  dsimp only [t14692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28941_ok,t28942_ok,t28943_ok,t28944_ok,t28945_ok,t28946_ok]
  decide +kernel
def t14691 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941544831431882c518828c2),(417,p 0x5cb5a8b969415448314318824418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14691_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,0,6,0,2,0] [] [] t14691 = true := by
  decide +kernel
def t14690 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96941544831468a41852082902),(417,p 0x5cb5a8b96941544831468841842082102),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14690_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,0,6,0,2,0] [] [] t14690 = true := by
  decide +kernel
def t14689 : CertTree := (.dual 48 [(2,p 0xb96b5172d282e990628f34518828c2),(1,p 0xb96b5172d282688e628d2c418820c2),(2,p 0xb96b5172d282288e628d24418820c2),(3,p 0x2e5ad42d292278c628b1c318818c2),(1,p 0x2e5ad43c63182108),(15,p 0x5ad6)] [])
theorem t14689_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,6,0,2,0] [7] [] t14689 = true := by
  decide +kernel
def t14688 : CertTree := (.branch false t28935 [(2,t28936),(3,t28937),(5,t28938),(7,t28939),(8,t28940)])
theorem t14688_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,0,0,2,7] [] [] t14688 = true := by
  dsimp only [t14688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28935_ok,t28936_ok,t28937_ok,t28938_ok,t28939_ok,t28940_ok]
  decide +kernel
def t14687 : CertTree := (.dual 10003 [(725,p 0x5cb5a85ad25ca41c88e628f2c518828c2),(1014,p 0x5cb5a85ad254841c78e628b1c318818c2),(145,p 0x172d6a16b48842078c628b1c318818c2),(435,p 0xb96b5063182108)] [])
theorem t14687_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,0,7,2,0] [] [] t14687 = true := by
  decide +kernel
def t14686 : CertTree := (.dual 10000 [(833,p 0x5cb5a8b96940a49c890628d2c518828c2),(417,p 0x5cb5a8b96940a49c890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t14686_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,7,0,2,0] [] [] t14686 = true := by
  decide +kernel
def t14685 : CertTree := (.dual 10000 [(106,p 0x5cb5a8bae5a0e2d0616829144718838c2),(639,p 0x5cb5a8bae5a0e210610828f2c518828c2),(851,p 0x172d6a2e890838b1c318818c2),(106,p 0x5cb5a84a52),(3298,p 0x5ad6)] [])
theorem t14685_ok : checkTreeNode 12 85 8 [1,3,0,0,5,7,6,0,0,2,0] [] [] t14685 = true := by
  decide +kernel
def t14684 : CertTree := (.dual 8 [(1,p 0x5cb5a8bae520e44731439882c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t14684_ok : checkTreeNode 12 85 8 [1,3,0,7,5,0,6,0,0,2,0] [] [] t14684 = true := by
  decide +kernel
def t14683 : CertTree := (.dual 10004 [(556,p 0x5cb5a8bae5a0e4c831478c41852082902),(555,p 0x5cb5a8ba2420e3c63142908),(1389,p 0x5cb5a8a9084063182108),(1389,p 0x172d6a1084063182108)] [])
theorem t14683_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,6,0,0,2,0] [] [] t14683 = true := by
  decide +kernel
def t14682 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c990628f34518828c2),(1,p 0xb96b5175c941c88e628d2c418820c2),(2,p 0xb96b5175c841c88e628d24418820c2),(3,p 0xb96b51744841c78c628b1c318818c2),(1,p 0x172d6a1084063182108),(15,p 0x5ad6)] [])
theorem t14682_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,0,0,2,0] [7] [] t14682 = true := by
  decide +kernel
def t14681 : CertTree := (.branch false t28929 [(2,t28930),(3,t28931),(6,t28932),(7,t28933),(8,t28934)])
theorem t14681_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,0,0,2,7] [] [] t14681 = true := by
  dsimp only [t14681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28929_ok,t28930_ok,t28931_ok,t28932_ok,t28933_ok,t28934_ok]
  decide +kernel
def t14680 : CertTree := (.dual 3 [(1,p 0x5cb5a85ad254f1ce60e728d1c318818c2)] [])
theorem t14680_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,0,7,2,0] [] [] t14680 = true := by
  decide +kernel
def t14679 : CertTree := (.branch false t28923 [(2,t28924),(3,t28925),(6,t28926),(8,t28927),(10,t28928)])
theorem t14679_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,7,0,2,0] [] [] t14679 = true := by
  dsimp only [t14679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28923_ok,t28924_ok,t28925_ok,t28926_ok,t28927_ok,t28928_ok]
  decide +kernel
def t14678 : CertTree := (.dual 13 [(1,p 0x5cb5a8bae5a0e250610828f34518828c2),(1,p 0x172d6a2e890838b1c318818c2)] [])
theorem t14678_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,7,0,0,2,0] [] [] t14678 = true := by
  decide +kernel
def t14677 : CertTree := (.dual 10 [(1,p 0x5cb5a8baea90730839439c834518828c2),(1,p 0x5cb5a8aa239ce)] [])
theorem t14677_ok : checkTreeNode 12 85 8 [1,3,0,7,5,6,0,0,0,2,0] [] [] t14677 = true := by
  decide +kernel
def t14676 : CertTree := (.conflictDup 0 3 4 6)
theorem t14676_ok : checkTreeNode 12 85 8 [1,3,7,0,5,6,0,0,0,2,0] [] [] t14676 = true := by
  decide +kernel
def t14675 : CertTree := (.dual 48 [(2,p 0xb96b5175d724e610728f34518828c2),(1,p 0xb96b5175d320e60e728d2c418820c2),(2,p 0xb96b5175d120e60e728d24418820c2),(3,p 0x5cb5a8ba288e730b1c318818c2),(1,p 0x2e5ad444739c2108),(15,p 0x5ad6)] [])
theorem t14675_ok : checkTreeNode 12 85 8 [1,3,0,0,5,6,0,0,0,2,0] [7] [] t14675 = true := by
  decide +kernel
def t6854 : CertTree := (.dual 10000 [(196,p 0xb96b5175d520e61e78c41862083102),(588,p 0xb96b5175d120e61e68841842082102),(196,p 0xb96b51755120e61a48841842082102),(785,p 0xb96b5154511ce61a2108),(392,p 0x2e5ad45511ce71a2108),(784,p 0x2e5ad45511ce7162108),(1177,p 0xb96b5111ce7162108)] [])
theorem t6854_ok : checkTreeNode 12 85 7 [1,3,6,0,0,5,0,0,0,2,0] [] [] t6854 = true := by
  decide +kernel
def t6853 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t6853_ok : checkTreeNode 12 85 7 [1,3,0,0,0,5,0,0,0,2,0] [6] [] t6853 = true := by
  decide +kernel
def t6851 : CertTree := (.dual 10002 [(256,p 0xb96b50b5a4baa88e628f2c518828c2),(257,p 0xb96b50b5a4baa78e628f2c518828c2),(1453,p 0xb96b50b5a4aa278c628b1c318818c2),(342,p 0xb96b50b5a489e78c628b1c318818c2),(1111,p 0x2e5ad43c63182108),(171,p 0xb96b5063182108)] [])
theorem t6851_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,0,6,2,0] [] [] t6851 = true := by
  decide +kernel
def t6850 : CertTree := (.branch false t14689 [(2,t14690),(3,t14691),(5,t14692),(6,t14693),(8,t14694),(10,t14695)])
theorem t6850_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,6,0,2,0] [] [] t6850 = true := by
  dsimp only [t6850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14689_ok,t14690_ok,t14691_ok,t14692_ok,t14693_ok,t14694_ok,t14695_ok]
  decide +kernel
def t6849 : CertTree := (.branch false t14682 [(2,t14683),(3,t14684),(5,t14685),(7,t14686),(8,t14687),(10,t14688)])
theorem t6849_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,6,0,0,2,0] [] [] t6849 = true := by
  dsimp only [t6849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14682_ok,t14683_ok,t14684_ok,t14685_ok,t14686_ok,t14687_ok,t14688_ok]
  decide +kernel
def t6848 : CertTree := (.branch false t14675 [(2,t14676),(3,t14677),(6,t14678),(7,t14679),(8,t14680),(10,t14681)])
theorem t6848_ok : checkTreeNode 12 85 7 [1,3,0,0,5,6,0,0,0,2,0] [] [] t6848 = true := by
  dsimp only [t6848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14675_ok,t14676_ok,t14677_ok,t14678_ok,t14679_ok,t14680_ok,t14681_ok]
  decide +kernel
def t6847 : CertTree := (.dual 9998 [(345,p 0xb96b5175d7448314398834518828c2),(345,p 0xb96b5175d5448314398834518828c2),(344,p 0xb96b5175d544731439882c518828c2),(690,p 0x5cb5a8aa279a318a)] [])
theorem t6847_ok : checkTreeNode 12 85 7 [1,3,0,6,5,0,0,0,0,2,0] [] [] t6847 = true := by
  decide +kernel
def t6846 : CertTree := (.dual 10000 [(312,p 0xb96b5175d74c831478c41852082902),(391,p 0xb96b5175d53c731458a41852082902),(1875,p 0xb96b51544f3463142108),(1563,p 0xb96b5113c63182108)] [])
theorem t6846_ok : checkTreeNode 12 85 7 [1,3,6,0,5,0,0,0,0,2,0] [] [] t6846 = true := by
  decide +kernel
def t6845 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae990628f34518828c2),(1,p 0x172d6a2eba688e628d2c418820c2),(2,p 0x172d6a2eba288e628d24418820c2),(3,p 0x172d6a2e8a278c628b1c318818c2),(1,p 0xb96b5113c63182108),(15,p 0x5ad6)] [])
theorem t6845_ok : checkTreeNode 12 85 7 [1,3,0,0,5,0,0,0,0,2,0] [6] [] t6845 = true := by
  decide +kernel
end Pure12L85
