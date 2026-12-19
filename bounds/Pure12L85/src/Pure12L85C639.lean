import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198708 : CertTree := (.dual 10000 [(10000,p 0x2108)] [])
theorem t198708_ok : checkTreeNode 12 85 14 [2,1,11,0,7,8,10,6,13,4,5] [] [] t198708 = true := by
  decide +kernel
def t198707 : CertTree := (.conflictDup 2 4 5 8)
theorem t198707_ok : checkTreeNode 12 85 14 [2,1,11,13,7,8,10,6,0,4,5] [] [] t198707 = true := by
  decide +kernel
def t198706 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198706_ok : checkTreeNode 12 85 14 [2,1,11,0,7,8,10,6,0,4,5] [13] [] t198706 = true := by
  decide +kernel
def t180083 : CertTree := (.conflictDup 4 6 7 9)
theorem t180083_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,7,6,12,4,5] [] [] t180083 = true := by
  decide +kernel
def t180082 : CertTree := (.conflictDup 1 3 6 8)
theorem t180082_ok : checkTreeNode 12 85 13 [2,1,12,11,8,10,7,6,0,4,5] [] [] t180082 = true := by
  decide +kernel
def t180081 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180081_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,7,6,0,4,5] [12] [] t180081 = true := by
  decide +kernel
def t180080 : CertTree := (.conflictDup 4 6 8 11)
theorem t180080_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,7,6,12,4,5] [] [] t180080 = true := by
  decide +kernel
def t180079 : CertTree := (.conflictDup 1 3 6 8)
theorem t180079_ok : checkTreeNode 12 85 13 [2,1,12,8,11,10,7,6,0,4,5] [] [] t180079 = true := by
  decide +kernel
def t180078 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180078_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,7,6,0,4,5] [12] [] t180078 = true := by
  decide +kernel
def t180077 : CertTree := (.conflictDup 6 8 8 10)
theorem t180077_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,10,6,12,4,5] [] [] t180077 = true := by
  decide +kernel
def t180076 : CertTree := (.conflictDup 2 4 5 8)
theorem t180076_ok : checkTreeNode 12 85 13 [2,1,12,11,8,7,10,6,0,4,5] [] [] t180076 = true := by
  decide +kernel
def t180075 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180075_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,10,6,0,4,5] [12] [] t180075 = true := by
  decide +kernel
def t180074 : CertTree := (.conflictDup 6 8 8 10)
theorem t180074_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,10,6,12,4,5] [] [] t180074 = true := by
  decide +kernel
def t180073 : CertTree := (.conflictDup 0 4 5 8)
theorem t180073_ok : checkTreeNode 12 85 13 [2,1,12,8,11,7,10,6,0,4,5] [] [] t180073 = true := by
  decide +kernel
def t180072 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180072_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,10,6,0,4,5] [12] [] t180072 = true := by
  decide +kernel
def t180071 : CertTree := (.conflictDup 4 6 7 9)
theorem t180071_ok : checkTreeNode 12 85 13 [2,1,0,10,7,11,8,6,12,4,5] [] [] t180071 = true := by
  decide +kernel
def t180070 : CertTree := (.conflictDup 0 4 5 8)
theorem t180070_ok : checkTreeNode 12 85 13 [2,1,12,10,7,11,8,6,0,4,5] [] [] t180070 = true := by
  decide +kernel
def t180069 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180069_ok : checkTreeNode 12 85 13 [2,1,0,10,7,11,8,6,0,4,5] [12] [] t180069 = true := by
  decide +kernel
def t180068 : CertTree := (.conflictDup 5 7 7 10)
theorem t180068_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,12,6,10,4,5] [] [] t180068 = true := by
  decide +kernel
def t180067 : CertTree := (.conflictDup 0 3 4 6)
theorem t180067_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,0,6,10,4,5] [] [] t180067 = true := by
  decide +kernel
def t180066 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180066_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,0,6,10,4,5] [12] [] t180066 = true := by
  decide +kernel
def t180065 : CertTree := (.branch false t198706 [(3,t198707),(8,t198708)])
theorem t180065_ok : checkTreeNode 12 85 13 [2,1,11,0,7,8,10,6,0,4,5] [] [] t180065 = true := by
  dsimp only [t180065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198706_ok,t198707_ok,t198708_ok]
  decide +kernel
def t180064 : CertTree := (.conflictDup 4 6 8 11)
theorem t180064_ok : checkTreeNode 12 85 13 [2,1,0,8,7,12,11,6,10,4,5] [] [] t180064 = true := by
  decide +kernel
def t180063 : CertTree := (.conflictDup 2 4 7 10)
theorem t180063_ok : checkTreeNode 12 85 13 [2,1,12,8,7,0,11,6,10,4,5] [] [] t180063 = true := by
  decide +kernel
def t180062 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180062_ok : checkTreeNode 12 85 13 [2,1,0,8,7,0,11,6,10,4,5] [12] [] t180062 = true := by
  decide +kernel
def t180061 : CertTree := (.conflictDup 4 6 6 8)
theorem t180061_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,12,6,10,4,5] [] [] t180061 = true := by
  decide +kernel
def t180060 : CertTree := (.conflictDup 2 4 7 10)
theorem t180060_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,0,6,10,4,5] [] [] t180060 = true := by
  decide +kernel
def t180059 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180059_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,0,6,10,4,5] [12] [] t180059 = true := by
  decide +kernel
def t180058 : CertTree := (.conflictDup 5 7 8 11)
theorem t180058_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,10,6,12,4,5] [] [] t180058 = true := by
  decide +kernel
def t180057 : CertTree := (.conflictDup 2 5 5 8)
theorem t180057_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,10,6,0,4,5] [] [] t180057 = true := by
  decide +kernel
def t180056 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180056_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,10,6,0,4,5] [12] [] t180056 = true := by
  decide +kernel
def t180055 : CertTree := (.conflictDup 4 6 8 11)
theorem t180055_ok : checkTreeNode 12 85 13 [2,1,0,7,10,11,8,6,12,4,5] [] [] t180055 = true := by
  decide +kernel
def t180054 : CertTree := (.conflictDup 2 4 5 7)
theorem t180054_ok : checkTreeNode 12 85 13 [2,1,12,7,10,11,8,6,0,4,5] [] [] t180054 = true := by
  decide +kernel
def t180053 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180053_ok : checkTreeNode 12 85 13 [2,1,0,7,10,11,8,6,0,4,5] [12] [] t180053 = true := by
  decide +kernel
def t180052 : CertTree := (.conflictDup 4 6 7 10)
theorem t180052_ok : checkTreeNode 12 85 13 [2,1,0,7,8,12,11,6,10,4,5] [] [] t180052 = true := by
  decide +kernel
def t180051 : CertTree := (.conflictDup 2 4 8 11)
theorem t180051_ok : checkTreeNode 12 85 13 [2,1,12,7,8,0,11,6,10,4,5] [] [] t180051 = true := by
  decide +kernel
def t180050 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180050_ok : checkTreeNode 12 85 13 [2,1,0,7,8,0,11,6,10,4,5] [12] [] t180050 = true := by
  decide +kernel
def t180049 : CertTree := (.conflictDup 5 7 8 11)
theorem t180049_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,10,6,12,4,5] [] [] t180049 = true := by
  decide +kernel
def t180048 : CertTree := (.conflictDup 2 5 5 8)
theorem t180048_ok : checkTreeNode 12 85 13 [2,1,12,7,8,11,10,6,0,4,5] [] [] t180048 = true := by
  decide +kernel
def t180047 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180047_ok : checkTreeNode 12 85 13 [2,1,0,7,8,11,10,6,0,4,5] [12] [] t180047 = true := by
  decide +kernel
def t180046 : CertTree := (.conflictDup 5 7 8 11)
theorem t180046_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,11,6,12,4,5] [] [] t180046 = true := by
  decide +kernel
def t180045 : CertTree := (.conflictDup 2 5 5 8)
theorem t180045_ok : checkTreeNode 12 85 13 [2,1,12,7,8,10,11,6,0,4,5] [] [] t180045 = true := by
  decide +kernel
def t180044 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180044_ok : checkTreeNode 12 85 13 [2,1,0,7,8,10,11,6,0,4,5] [12] [] t180044 = true := by
  decide +kernel
def t148328 : CertTree := (.conflictDup 5 7 8 10)
theorem t148328_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,7,6,11,4,5] [] [] t148328 = true := by
  decide +kernel
def t148327 : CertTree := (.conflictDup 3 5 5 8)
theorem t148327_ok : checkTreeNode 12 85 12 [2,1,0,11,10,8,7,6,0,4,5] [] [] t148327 = true := by
  decide +kernel
def t148326 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148326_ok : checkTreeNode 12 85 12 [2,1,11,0,10,8,7,6,0,4,5] [] [] t148326 = true := by
  decide +kernel
def t148325 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148325_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,7,6,0,4,5] [11] [] t148325 = true := by
  decide +kernel
def t148324 : CertTree := (.conflictDup 5 7 8 10)
theorem t148324_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,7,6,11,4,5] [] [] t148324 = true := by
  decide +kernel
def t148323 : CertTree := (.conflictDup 3 5 5 8)
theorem t148323_ok : checkTreeNode 12 85 12 [2,1,0,10,11,8,7,6,0,4,5] [] [] t148323 = true := by
  decide +kernel
def t148322 : CertTree := (.conflictDup 2 4 5 8)
theorem t148322_ok : checkTreeNode 12 85 12 [2,1,11,10,0,8,7,6,0,4,5] [] [] t148322 = true := by
  decide +kernel
def t148321 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148321_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,7,6,0,4,5] [11] [] t148321 = true := by
  decide +kernel
def t148320 : CertTree := (.conflictDup 5 7 7 9)
theorem t148320_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,7,6,11,4,5] [] [] t148320 = true := by
  decide +kernel
def t148319 : CertTree := (.branch false t180081 [(2,t180082),(8,t180083)])
theorem t148319_ok : checkTreeNode 12 85 12 [2,1,0,11,8,10,7,6,0,4,5] [] [] t148319 = true := by
  dsimp only [t148319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180081_ok,t180082_ok,t180083_ok]
  decide +kernel
def t148318 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148318_ok : checkTreeNode 12 85 12 [2,1,11,0,8,10,7,6,0,4,5] [] [] t148318 = true := by
  decide +kernel
def t148317 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148317_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,7,6,0,4,5] [11] [] t148317 = true := by
  decide +kernel
def t148316 : CertTree := (.dual 10002 [(909,p 0x44831431882c518820c2),(455,p 0x448314318824418820c2),(454,p 0x318c)] [])
theorem t148316_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,7,6,11,4,5] [] [] t148316 = true := by
  decide +kernel
def t148315 : CertTree := (.conflictDup 3 5 5 7)
theorem t148315_ok : checkTreeNode 12 85 12 [2,1,0,10,8,11,7,6,0,4,5] [] [] t148315 = true := by
  decide +kernel
def t148314 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t148314_ok : checkTreeNode 12 85 12 [2,1,11,10,8,0,7,6,0,4,5] [] [] t148314 = true := by
  decide +kernel
def t148313 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148313_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,7,6,0,4,5] [11] [] t148313 = true := by
  decide +kernel
def t148312 : CertTree := (.conflictDup 5 7 7 9)
theorem t148312_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,7,6,11,4,5] [] [] t148312 = true := by
  decide +kernel
def t148311 : CertTree := (.branch false t180078 [(2,t180079),(8,t180080)])
theorem t148311_ok : checkTreeNode 12 85 12 [2,1,0,8,11,10,7,6,0,4,5] [] [] t148311 = true := by
  dsimp only [t148311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180078_ok,t180079_ok,t180080_ok]
  decide +kernel
def t148310 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t148310_ok : checkTreeNode 12 85 12 [2,1,11,8,0,10,7,6,0,4,5] [] [] t148310 = true := by
  decide +kernel
def t148309 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148309_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,7,6,0,4,5] [11] [] t148309 = true := by
  decide +kernel
def t148308 : CertTree := (.dual 10003 [(714,p 0x4c831431882c418820c2),(715,p 0x44731431882c418820c2)] [])
theorem t148308_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,7,6,11,4,5] [] [] t148308 = true := by
  decide +kernel
def t148307 : CertTree := (.conflictDup 3 5 5 7)
theorem t148307_ok : checkTreeNode 12 85 12 [2,1,0,8,10,11,7,6,0,4,5] [] [] t148307 = true := by
  decide +kernel
def t148306 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t148306_ok : checkTreeNode 12 85 12 [2,1,11,8,10,0,7,6,0,4,5] [] [] t148306 = true := by
  decide +kernel
def t148305 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148305_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,7,6,0,4,5] [11] [] t148305 = true := by
  decide +kernel
def t148304 : CertTree := (.conflictDup 5 7 8 10)
theorem t148304_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,8,6,11,4,5] [] [] t148304 = true := by
  decide +kernel
def t148303 : CertTree := (.conflictDup 3 5 5 8)
theorem t148303_ok : checkTreeNode 12 85 12 [2,1,0,11,10,7,8,6,0,4,5] [] [] t148303 = true := by
  decide +kernel
def t148302 : CertTree := (.conflictDup 0 3 6 8)
theorem t148302_ok : checkTreeNode 12 85 12 [2,1,11,0,10,7,8,6,0,4,5] [] [] t148302 = true := by
  decide +kernel
def t148301 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148301_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,8,6,0,4,5] [11] [] t148301 = true := by
  decide +kernel
def t148300 : CertTree := (.conflictDup 5 7 8 10)
theorem t148300_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,8,6,11,4,5] [] [] t148300 = true := by
  decide +kernel
def t148299 : CertTree := (.conflictDup 3 5 5 8)
theorem t148299_ok : checkTreeNode 12 85 12 [2,1,0,10,11,7,8,6,0,4,5] [] [] t148299 = true := by
  decide +kernel
def t148298 : CertTree := (.conflictDup 0 3 6 8)
theorem t148298_ok : checkTreeNode 12 85 12 [2,1,11,10,0,7,8,6,0,4,5] [] [] t148298 = true := by
  decide +kernel
def t148297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148297_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,8,6,0,4,5] [11] [] t148297 = true := by
  decide +kernel
def t148296 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t148296_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,11,6,10,4,5] [] [] t148296 = true := by
  decide +kernel
def t148295 : CertTree := (.conflictDup 3 5 8 11)
theorem t148295_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,0,6,10,4,5] [] [] t148295 = true := by
  decide +kernel
def t148294 : CertTree := (.conflictDup 0 3 8 10)
theorem t148294_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,0,6,10,4,5] [] [] t148294 = true := by
  decide +kernel
def t148293 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148293_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,0,6,10,4,5] [11] [] t148293 = true := by
  decide +kernel
def t148292 : CertTree := (.conflictDup 4 6 8 10)
theorem t148292_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,10,6,11,4,5] [] [] t148292 = true := by
  decide +kernel
def t148291 : CertTree := (.branch false t180075 [(2,t180076),(8,t180077)])
theorem t148291_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,10,6,0,4,5] [] [] t148291 = true := by
  dsimp only [t148291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180075_ok,t180076_ok,t180077_ok]
  decide +kernel
def t148290 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t148290_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,10,6,0,4,5] [] [] t148290 = true := by
  decide +kernel
def t148289 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148289_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,10,6,0,4,5] [11] [] t148289 = true := by
  decide +kernel
def t148288 : CertTree := (.conflictDup 4 6 8 10)
theorem t148288_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,0,6,11,4,5] [] [] t148288 = true := by
  decide +kernel
def t148287 : CertTree := (.conflictDup 3 5 5 7)
theorem t148287_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,11,6,0,4,5] [] [] t148287 = true := by
  decide +kernel
def t148286 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t148286_ok : checkTreeNode 12 85 12 [2,1,11,10,8,7,0,6,0,4,5] [] [] t148286 = true := by
  decide +kernel
def t148285 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148285_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,0,6,0,4,5] [11] [] t148285 = true := by
  decide +kernel
def t148284 : CertTree := (.conflictDup 5 7 7 9)
theorem t148284_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,10,6,11,4,5] [] [] t148284 = true := by
  decide +kernel
def t148283 : CertTree := (.branch false t180072 [(2,t180073),(8,t180074)])
theorem t148283_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,10,6,0,4,5] [] [] t148283 = true := by
  dsimp only [t148283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180072_ok,t180073_ok,t180074_ok]
  decide +kernel
def t148282 : CertTree := (.dual 5 [(1,p 0x1729281a3148),(1,p 0x294a)] [])
theorem t148282_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,10,6,0,4,5] [] [] t148282 = true := by
  decide +kernel
def t148281 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148281_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,10,6,0,4,5] [11] [] t148281 = true := by
  decide +kernel
def t148280 : CertTree := (.conflictDup 4 6 7 9)
theorem t148280_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,0,6,11,4,5] [] [] t148280 = true := by
  decide +kernel
def t148279 : CertTree := (.conflictDup 4 6 6 8)
theorem t148279_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,11,6,0,4,5] [] [] t148279 = true := by
  decide +kernel
def t148278 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t148278_ok : checkTreeNode 12 85 12 [2,1,11,8,10,7,0,6,0,4,5] [] [] t148278 = true := by
  decide +kernel
def t148277 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148277_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,0,6,0,4,5] [11] [] t148277 = true := by
  decide +kernel
def t148276 : CertTree := (.conflictDup 4 6 7 9)
theorem t148276_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,8,6,11,4,5] [] [] t148276 = true := by
  decide +kernel
def t148275 : CertTree := (.conflictDup 3 5 5 7)
theorem t148275_ok : checkTreeNode 12 85 12 [2,1,0,11,7,10,8,6,0,4,5] [] [] t148275 = true := by
  decide +kernel
def t148274 : CertTree := (.conflictDup 0 3 6 8)
theorem t148274_ok : checkTreeNode 12 85 12 [2,1,11,0,7,10,8,6,0,4,5] [] [] t148274 = true := by
  decide +kernel
def t148273 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148273_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,8,6,0,4,5] [11] [] t148273 = true := by
  decide +kernel
def t148272 : CertTree := (.conflictDup 3 5 7 9)
theorem t148272_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,8,6,11,4,5] [] [] t148272 = true := by
  decide +kernel
def t148271 : CertTree := (.branch false t180069 [(2,t180070),(8,t180071)])
theorem t148271_ok : checkTreeNode 12 85 12 [2,1,0,10,7,11,8,6,0,4,5] [] [] t148271 = true := by
  dsimp only [t148271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180069_ok,t180070_ok,t180071_ok]
  decide +kernel
def t148270 : CertTree := (.conflictDup 0 3 6 8)
theorem t148270_ok : checkTreeNode 12 85 12 [2,1,11,10,7,0,8,6,0,4,5] [] [] t148270 = true := by
  decide +kernel
def t148269 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148269_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,8,6,0,4,5] [11] [] t148269 = true := by
  decide +kernel
def t148268 : CertTree := (.conflictDup 5 7 8 11)
theorem t148268_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,11,6,10,4,5] [] [] t148268 = true := by
  decide +kernel
def t148267 : CertTree := (.branch false t180066 [(2,t180067),(6,t180068)])
theorem t148267_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,0,6,10,4,5] [] [] t148267 = true := by
  dsimp only [t148267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180066_ok,t180067_ok,t180068_ok]
  decide +kernel
def t148266 : CertTree := (.conflictDup 0 3 8 10)
theorem t148266_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,0,6,10,4,5] [] [] t148266 = true := by
  decide +kernel
def t148265 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t148265_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,0,6,10,4,5] [11] [] t148265 = true := by
  decide +kernel
def t148264 : CertTree := (.conflictDup 4 6 8 10)
theorem t148264_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,10,6,11,4,5] [] [] t148264 = true := by
  decide +kernel
def t148263 : CertTree := (.conflictDup 3 5 5 7)
theorem t148263_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,10,6,0,4,5] [] [] t148263 = true := by
  decide +kernel
def t148262 : CertTree := (.advance 1 3 t180065)
theorem t148262_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,10,6,0,4,5] [] [] t148262 = true := by
  dsimp only [t148262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180065_ok]
  decide +kernel
def t148261 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148261_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,10,6,0,4,5] [11] [] t148261 = true := by
  decide +kernel
def t148260 : CertTree := (.conflictDup 4 6 8 10)
theorem t148260_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,0,6,11,4,5] [] [] t148260 = true := by
  decide +kernel
def t148259 : CertTree := (.conflictDup 3 5 6 8)
theorem t148259_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,11,6,0,4,5] [] [] t148259 = true := by
  decide +kernel
def t148258 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t148258_ok : checkTreeNode 12 85 12 [2,1,11,10,7,8,0,6,0,4,5] [] [] t148258 = true := by
  decide +kernel
def t148257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148257_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,0,6,0,4,5] [11] [] t148257 = true := by
  decide +kernel
def t148256 : CertTree := (.branch false t180062 [(2,t180063),(5,t180064)])
theorem t148256_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,11,6,10,4,5] [] [] t148256 = true := by
  dsimp only [t148256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180062_ok,t180063_ok,t180064_ok]
  decide +kernel
def t148255 : CertTree := (.branch false t180059 [(2,t180060),(6,t180061)])
theorem t148255_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,0,6,10,4,5] [] [] t148255 = true := by
  dsimp only [t148255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180059_ok,t180060_ok,t180061_ok]
  decide +kernel
def t148254 : CertTree := (.conflictDup 2 4 8 11)
theorem t148254_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,0,6,10,4,5] [] [] t148254 = true := by
  decide +kernel
def t148253 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148253_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,0,6,10,4,5] [11] [] t148253 = true := by
  decide +kernel
def t148252 : CertTree := (.conflictDup 3 5 8 10)
theorem t148252_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,10,6,11,4,5] [] [] t148252 = true := by
  decide +kernel
def t148251 : CertTree := (.branch false t180056 [(2,t180057),(8,t180058)])
theorem t148251_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,10,6,0,4,5] [] [] t148251 = true := by
  dsimp only [t148251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180056_ok,t180057_ok,t180058_ok]
  decide +kernel
def t148250 : CertTree := (.dual 10003 [(714,p 0x5cb4a04a4e4483143988),(715,p 0x5cb4a04a4e4473143188)] [])
theorem t148250_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,10,6,0,4,5] [] [] t148250 = true := by
  decide +kernel
def t148249 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148249_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,10,6,0,4,5] [11] [] t148249 = true := by
  decide +kernel
def t148248 : CertTree := (.conflictDup 3 5 8 10)
theorem t148248_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,0,6,11,4,5] [] [] t148248 = true := by
  decide +kernel
def t148247 : CertTree := (.conflictDup 4 6 6 8)
theorem t148247_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,11,6,0,4,5] [] [] t148247 = true := by
  decide +kernel
def t148246 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t148246_ok : checkTreeNode 12 85 12 [2,1,11,8,7,10,0,6,0,4,5] [] [] t148246 = true := by
  decide +kernel
def t148245 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148245_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,0,6,0,4,5] [11] [] t148245 = true := by
  decide +kernel
def t148244 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t148244_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,8,6,11,4,5] [] [] t148244 = true := by
  decide +kernel
def t148243 : CertTree := (.conflictDup 3 5 5 7)
theorem t148243_ok : checkTreeNode 12 85 12 [2,1,0,7,11,10,8,6,0,4,5] [] [] t148243 = true := by
  decide +kernel
def t148242 : CertTree := (.conflictDup 0 3 6 8)
theorem t148242_ok : checkTreeNode 12 85 12 [2,1,11,7,0,10,8,6,0,4,5] [] [] t148242 = true := by
  decide +kernel
def t148241 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148241_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,8,6,0,4,5] [11] [] t148241 = true := by
  decide +kernel
def t148240 : CertTree := (.conflictDup 3 5 7 9)
theorem t148240_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,8,6,11,4,5] [] [] t148240 = true := by
  decide +kernel
def t148239 : CertTree := (.branch false t180053 [(2,t180054),(8,t180055)])
theorem t148239_ok : checkTreeNode 12 85 12 [2,1,0,7,10,11,8,6,0,4,5] [] [] t148239 = true := by
  dsimp only [t148239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180053_ok,t180054_ok,t180055_ok]
  decide +kernel
def t148238 : CertTree := (.conflictDup 0 3 6 8)
theorem t148238_ok : checkTreeNode 12 85 12 [2,1,11,7,10,0,8,6,0,4,5] [] [] t148238 = true := by
  decide +kernel
def t148237 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148237_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,8,6,0,4,5] [11] [] t148237 = true := by
  decide +kernel
def t148236 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t148236_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,10,6,11,4,5] [] [] t148236 = true := by
  decide +kernel
def t148235 : CertTree := (.conflictDup 3 5 5 7)
theorem t148235_ok : checkTreeNode 12 85 12 [2,1,0,7,11,8,10,6,0,4,5] [] [] t148235 = true := by
  decide +kernel
def t148234 : CertTree := (.conflictDup 2 4 5 7)
theorem t148234_ok : checkTreeNode 12 85 12 [2,1,11,7,0,8,10,6,0,4,5] [] [] t148234 = true := by
  decide +kernel
def t148233 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148233_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,10,6,0,4,5] [11] [] t148233 = true := by
  decide +kernel
def t148232 : CertTree := (.conflictDup 3 5 7 9)
theorem t148232_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,0,6,11,4,5] [] [] t148232 = true := by
  decide +kernel
def t148231 : CertTree := (.conflictDup 3 5 6 8)
theorem t148231_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,11,6,0,4,5] [] [] t148231 = true := by
  decide +kernel
def t148230 : CertTree := (.conflictDup 2 4 4 6)
theorem t148230_ok : checkTreeNode 12 85 12 [2,1,11,7,10,8,0,6,0,4,5] [] [] t148230 = true := by
  decide +kernel
def t148229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148229_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,0,6,0,4,5] [11] [] t148229 = true := by
  decide +kernel
def t148228 : CertTree := (.branch false t180050 [(2,t180051),(5,t180052)])
theorem t148228_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,11,6,10,4,5] [] [] t148228 = true := by
  dsimp only [t148228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180050_ok,t180051_ok,t180052_ok]
  decide +kernel
def t148227 : CertTree := (.conflictDup 4 6 8 11)
theorem t148227_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,0,6,10,4,5] [] [] t148227 = true := by
  decide +kernel
def t148226 : CertTree := (.conflictDup 1 4 8 11)
theorem t148226_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,0,6,10,4,5] [] [] t148226 = true := by
  decide +kernel
def t148225 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t148225_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,0,6,10,4,5] [11] [] t148225 = true := by
  decide +kernel
def t148224 : CertTree := (.conflictDup 3 5 8 10)
theorem t148224_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,10,6,11,4,5] [] [] t148224 = true := by
  decide +kernel
def t148223 : CertTree := (.branch false t180047 [(2,t180048),(8,t180049)])
theorem t148223_ok : checkTreeNode 12 85 12 [2,1,0,7,8,11,10,6,0,4,5] [] [] t148223 = true := by
  dsimp only [t148223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180047_ok,t180048_ok,t180049_ok]
  decide +kernel
def t148222 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t148222_ok : checkTreeNode 12 85 12 [2,1,11,7,8,0,10,6,0,4,5] [] [] t148222 = true := by
  decide +kernel
def t148221 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148221_ok : checkTreeNode 12 85 12 [2,1,0,7,8,0,10,6,0,4,5] [11] [] t148221 = true := by
  decide +kernel
def t148220 : CertTree := (.conflictDup 3 5 8 10)
theorem t148220_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,0,6,11,4,5] [] [] t148220 = true := by
  decide +kernel
def t148219 : CertTree := (.branch false t180044 [(2,t180045),(8,t180046)])
theorem t148219_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,11,6,0,4,5] [] [] t148219 = true := by
  dsimp only [t148219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180044_ok,t180045_ok,t180046_ok]
  decide +kernel
def t148218 : CertTree := (.conflictDup 2 4 4 6)
theorem t148218_ok : checkTreeNode 12 85 12 [2,1,11,7,8,10,0,6,0,4,5] [] [] t148218 = true := by
  decide +kernel
def t148217 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148217_ok : checkTreeNode 12 85 12 [2,1,0,7,8,10,0,6,0,4,5] [11] [] t148217 = true := by
  decide +kernel
def t108584 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t108584_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,7,6,10,4,5] [] [] t108584 = true := by
  decide +kernel
def t108583 : CertTree := (.branch false t148325 [(2,t148326),(3,t148327),(8,t148328)])
theorem t108583_ok : checkTreeNode 12 85 11 [2,1,0,0,10,8,7,6,0,4,5] [] [] t108583 = true := by
  dsimp only [t108583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148325_ok,t148326_ok,t148327_ok,t148328_ok]
  decide +kernel
def t108582 : CertTree := (.branch false t148321 [(2,t148322),(4,t148323),(8,t148324)])
theorem t108582_ok : checkTreeNode 12 85 11 [2,1,0,10,0,8,7,6,0,4,5] [] [] t108582 = true := by
  dsimp only [t108582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148321_ok,t148322_ok,t148323_ok,t148324_ok]
  decide +kernel
def t108581 : CertTree := (.conflictDup 0 3 6 8)
theorem t108581_ok : checkTreeNode 12 85 11 [2,1,10,0,0,8,7,6,0,4,5] [] [] t108581 = true := by
  decide +kernel
def t108580 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t108580_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,7,6,0,4,5] [10] [] t108580 = true := by
  decide +kernel
def t108579 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t108579_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,7,6,10,4,5] [] [] t108579 = true := by
  decide +kernel
def t108578 : CertTree := (.branch false t148317 [(2,t148318),(3,t148319),(8,t148320)])
theorem t108578_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,7,6,0,4,5] [] [] t108578 = true := by
  dsimp only [t108578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148317_ok,t148318_ok,t148319_ok,t148320_ok]
  decide +kernel
def t108577 : CertTree := (.branch false t148313 [(2,t148314),(5,t148315),(8,t148316)])
theorem t108577_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,7,6,0,4,5] [] [] t108577 = true := by
  dsimp only [t108577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148313_ok,t148314_ok,t148315_ok,t148316_ok]
  decide +kernel
def t108576 : CertTree := (.conflictDup 0 3 6 8)
theorem t108576_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,7,6,0,4,5] [] [] t108576 = true := by
  decide +kernel
def t108575 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108575_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,7,6,0,4,5] [10] [] t108575 = true := by
  decide +kernel
def t108574 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t108574_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,7,6,10,4,5] [] [] t108574 = true := by
  decide +kernel
def t108573 : CertTree := (.branch false t148309 [(2,t148310),(4,t148311),(8,t148312)])
theorem t108573_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,7,6,0,4,5] [] [] t108573 = true := by
  dsimp only [t108573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148309_ok,t148310_ok,t148311_ok,t148312_ok]
  decide +kernel
def t108572 : CertTree := (.branch false t148305 [(2,t148306),(5,t148307),(8,t148308)])
theorem t108572_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,7,6,0,4,5] [] [] t108572 = true := by
  dsimp only [t108572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148305_ok,t148306_ok,t148307_ok,t148308_ok]
  decide +kernel
def t108571 : CertTree := (.conflictDup 0 3 6 8)
theorem t108571_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,7,6,0,4,5] [] [] t108571 = true := by
  decide +kernel
def t108570 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t108570_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,7,6,0,4,5] [10] [] t108570 = true := by
  decide +kernel
def t108569 : CertTree := (.conflictDup 6 8 8 10)
theorem t108569_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,8,6,10,4,5] [] [] t108569 = true := by
  decide +kernel
def t108568 : CertTree := (.branch false t148301 [(2,t148302),(3,t148303),(8,t148304)])
theorem t108568_ok : checkTreeNode 12 85 11 [2,1,0,0,10,7,8,6,0,4,5] [] [] t108568 = true := by
  dsimp only [t108568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148301_ok,t148302_ok,t148303_ok,t148304_ok]
  decide +kernel
def t108567 : CertTree := (.branch false t148297 [(2,t148298),(4,t148299),(8,t148300)])
theorem t108567_ok : checkTreeNode 12 85 11 [2,1,0,10,0,7,8,6,0,4,5] [] [] t108567 = true := by
  dsimp only [t108567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148297_ok,t148298_ok,t148299_ok,t148300_ok]
  decide +kernel
def t108566 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t108566_ok : checkTreeNode 12 85 11 [2,1,10,0,0,7,8,6,0,4,5] [] [] t108566 = true := by
  decide +kernel
def t108565 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t108565_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,8,6,0,4,5] [10] [] t108565 = true := by
  decide +kernel
def t108564 : CertTree := (.branch false t148293 [(2,t148294),(3,t148295),(6,t148296)])
theorem t108564_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,0,6,10,4,5] [] [] t108564 = true := by
  dsimp only [t108564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148293_ok,t148294_ok,t148295_ok,t148296_ok]
  decide +kernel
def t108563 : CertTree := (.branch false t148289 [(2,t148290),(3,t148291),(8,t148292)])
theorem t108563_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,10,6,0,4,5] [] [] t108563 = true := by
  dsimp only [t108563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148289_ok,t148290_ok,t148291_ok,t148292_ok]
  decide +kernel
def t108562 : CertTree := (.branch false t148285 [(2,t148286),(6,t148287),(8,t148288)])
theorem t108562_ok : checkTreeNode 12 85 11 [2,1,0,10,8,7,0,6,0,4,5] [] [] t108562 = true := by
  dsimp only [t108562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148285_ok,t148286_ok,t148287_ok,t148288_ok]
  decide +kernel
def t108561 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t108561_ok : checkTreeNode 12 85 11 [2,1,10,0,8,7,0,6,0,4,5] [] [] t108561 = true := by
  decide +kernel
def t108560 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108560_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,0,6,0,4,5] [10] [] t108560 = true := by
  decide +kernel
def t108559 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t108559_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,6,10,4,5] [] [] t108559 = true := by
  decide +kernel
def t108558 : CertTree := (.branch false t148281 [(2,t148282),(4,t148283),(8,t148284)])
theorem t108558_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,10,6,0,4,5] [] [] t108558 = true := by
  dsimp only [t108558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148281_ok,t148282_ok,t148283_ok,t148284_ok]
  decide +kernel
def t108557 : CertTree := (.branch false t148277 [(2,t148278),(6,t148279),(8,t148280)])
theorem t108557_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,0,6,0,4,5] [] [] t108557 = true := by
  dsimp only [t108557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148277_ok,t148278_ok,t148279_ok,t148280_ok]
  decide +kernel
def t108556 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t108556_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,0,6,0,4,5] [] [] t108556 = true := by
  decide +kernel
def t108555 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108555_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,6,0,4,5] [10] [] t108555 = true := by
  decide +kernel
def t108554 : CertTree := (.conflictDup 6 8 8 10)
theorem t108554_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,8,6,10,4,5] [] [] t108554 = true := by
  decide +kernel
def t108553 : CertTree := (.branch false t148273 [(2,t148274),(3,t148275),(8,t148276)])
theorem t108553_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,8,6,0,4,5] [] [] t108553 = true := by
  dsimp only [t108553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148273_ok,t148274_ok,t148275_ok,t148276_ok]
  decide +kernel
def t108552 : CertTree := (.branch false t148269 [(2,t148270),(5,t148271),(8,t148272)])
theorem t108552_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,8,6,0,4,5] [] [] t108552 = true := by
  dsimp only [t108552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148269_ok,t148270_ok,t148271_ok,t148272_ok]
  decide +kernel
def t108551 : CertTree := (.dual 2 [(1,p 0x1494863182108),(1,p 0x63182108)] [])
theorem t108551_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,8,6,0,4,5] [] [] t108551 = true := by
  decide +kernel
def t108550 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108550_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,8,6,0,4,5] [10] [] t108550 = true := by
  decide +kernel
def t108549 : CertTree := (.branch false t148265 [(2,t148266),(3,t148267),(6,t148268)])
theorem t108549_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,0,6,10,4,5] [] [] t108549 = true := by
  dsimp only [t108549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148265_ok,t148266_ok,t148267_ok,t148268_ok]
  decide +kernel
def t108548 : CertTree := (.branch false t148261 [(2,t148262),(3,t148263),(8,t148264)])
theorem t108548_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,10,6,0,4,5] [] [] t108548 = true := by
  dsimp only [t108548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148261_ok,t148262_ok,t148263_ok,t148264_ok]
  decide +kernel
def t108547 : CertTree := (.branch false t148257 [(2,t148258),(6,t148259),(8,t148260)])
theorem t108547_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,0,6,0,4,5] [] [] t108547 = true := by
  dsimp only [t108547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148257_ok,t148258_ok,t148259_ok,t148260_ok]
  decide +kernel
def t108546 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t108546_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,0,6,0,4,5] [] [] t108546 = true := by
  decide +kernel
def t108545 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t108545_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,0,6,0,4,5] [10] [] t108545 = true := by
  decide +kernel
def t108544 : CertTree := (.branch false t148253 [(2,t148254),(5,t148255),(6,t148256)])
theorem t108544_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,0,6,10,4,5] [] [] t108544 = true := by
  dsimp only [t108544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148253_ok,t148254_ok,t148255_ok,t148256_ok]
  decide +kernel
def t108543 : CertTree := (.branch false t148249 [(2,t148250),(5,t148251),(8,t148252)])
theorem t108543_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,10,6,0,4,5] [] [] t108543 = true := by
  dsimp only [t108543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148249_ok,t148250_ok,t148251_ok,t148252_ok]
  decide +kernel
def t108542 : CertTree := (.branch false t148245 [(2,t148246),(6,t148247),(8,t148248)])
theorem t108542_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,0,6,0,4,5] [] [] t108542 = true := by
  dsimp only [t108542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148245_ok,t148246_ok,t148247_ok,t148248_ok]
  decide +kernel
def t108541 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t108541_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,0,6,0,4,5] [] [] t108541 = true := by
  decide +kernel
def t108540 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108540_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,0,6,0,4,5] [10] [] t108540 = true := by
  decide +kernel
def t108539 : CertTree := (.conflictDup 6 8 8 10)
theorem t108539_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,8,6,10,4,5] [] [] t108539 = true := by
  decide +kernel
def t108538 : CertTree := (.branch false t148241 [(2,t148242),(4,t148243),(8,t148244)])
theorem t108538_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,8,6,0,4,5] [] [] t108538 = true := by
  dsimp only [t108538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148241_ok,t148242_ok,t148243_ok,t148244_ok]
  decide +kernel
def t108537 : CertTree := (.branch false t148237 [(2,t148238),(5,t148239),(8,t148240)])
theorem t108537_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,8,6,0,4,5] [] [] t108537 = true := by
  dsimp only [t108537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148237_ok,t148238_ok,t148239_ok,t148240_ok]
  decide +kernel
def t108536 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t108536_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,8,6,0,4,5] [] [] t108536 = true := by
  decide +kernel
def t108535 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t108535_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,8,6,0,4,5] [10] [] t108535 = true := by
  decide +kernel
def t108534 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t108534_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,0,6,10,4,5] [] [] t108534 = true := by
  decide +kernel
def t108533 : CertTree := (.branch false t148233 [(2,t148234),(4,t148235),(8,t148236)])
theorem t108533_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,10,6,0,4,5] [] [] t108533 = true := by
  dsimp only [t108533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148233_ok,t148234_ok,t148235_ok,t148236_ok]
  decide +kernel
def t108532 : CertTree := (.branch false t148229 [(2,t148230),(6,t148231),(8,t148232)])
theorem t108532_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,0,6,0,4,5] [] [] t108532 = true := by
  dsimp only [t108532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148229_ok,t148230_ok,t148231_ok,t148232_ok]
  decide +kernel
def t108531 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t108531_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,0,6,0,4,5] [] [] t108531 = true := by
  decide +kernel
def t108530 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108530_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,0,6,0,4,5] [10] [] t108530 = true := by
  decide +kernel
def t108529 : CertTree := (.branch false t148225 [(2,t148226),(5,t148227),(6,t148228)])
theorem t108529_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,0,6,10,4,5] [] [] t108529 = true := by
  dsimp only [t108529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148225_ok,t148226_ok,t148227_ok,t148228_ok]
  decide +kernel
def t108528 : CertTree := (.branch false t148221 [(2,t148222),(5,t148223),(8,t148224)])
theorem t108528_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,10,6,0,4,5] [] [] t108528 = true := by
  dsimp only [t108528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148221_ok,t148222_ok,t148223_ok,t148224_ok]
  decide +kernel
def t108527 : CertTree := (.branch false t148217 [(2,t148218),(6,t148219),(8,t148220)])
theorem t108527_ok : checkTreeNode 12 85 11 [2,1,0,7,8,10,0,6,0,4,5] [] [] t108527 = true := by
  dsimp only [t108527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148217_ok,t148218_ok,t148219_ok,t148220_ok]
  decide +kernel
def t108526 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t108526_ok : checkTreeNode 12 85 11 [2,1,10,7,8,0,0,6,0,4,5] [] [] t108526 = true := by
  decide +kernel
def t108525 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108525_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,0,6,0,4,5] [10] [] t108525 = true := by
  decide +kernel
def t70520 : CertTree := (.branch false t108580 [(2,t108581),(3,t108582),(4,t108583),(8,t108584)])
theorem t70520_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,7,6,0,4,5] [] [] t70520 = true := by
  dsimp only [t70520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108580_ok,t108581_ok,t108582_ok,t108583_ok,t108584_ok]
  decide +kernel
def t70519 : CertTree := (.branch false t108575 [(2,t108576),(3,t108577),(5,t108578),(8,t108579)])
theorem t70519_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,6,0,4,5] [] [] t70519 = true := by
  dsimp only [t70519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108575_ok,t108576_ok,t108577_ok,t108578_ok,t108579_ok]
  decide +kernel
def t70518 : CertTree := (.branch false t108570 [(2,t108571),(4,t108572),(5,t108573),(8,t108574)])
theorem t70518_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,6,0,4,5] [] [] t70518 = true := by
  dsimp only [t70518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108570_ok,t108571_ok,t108572_ok,t108573_ok,t108574_ok]
  decide +kernel
def t70517 : CertTree := (.branch false t108565 [(2,t108566),(3,t108567),(4,t108568),(8,t108569)])
theorem t70517_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,6,0,4,5] [] [] t70517 = true := by
  dsimp only [t70517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108565_ok,t108566_ok,t108567_ok,t108568_ok,t108569_ok]
  decide +kernel
def t70516 : CertTree := (.branch false t108560 [(2,t108561),(3,t108562),(6,t108563),(8,t108564)])
theorem t70516_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,6,0,4,5] [] [] t70516 = true := by
  dsimp only [t70516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108560_ok,t108561_ok,t108562_ok,t108563_ok,t108564_ok]
  decide +kernel
def t70515 : CertTree := (.branch false t108555 [(2,t108556),(4,t108557),(6,t108558),(8,t108559)])
theorem t70515_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,6,0,4,5] [] [] t70515 = true := by
  dsimp only [t70515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108555_ok,t108556_ok,t108557_ok,t108558_ok,t108559_ok]
  decide +kernel
def t70514 : CertTree := (.branch false t108550 [(2,t108551),(3,t108552),(5,t108553),(8,t108554)])
theorem t70514_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,6,0,4,5] [] [] t70514 = true := by
  dsimp only [t70514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108550_ok,t108551_ok,t108552_ok,t108553_ok,t108554_ok]
  decide +kernel
def t70513 : CertTree := (.branch false t108545 [(2,t108546),(3,t108547),(6,t108548),(8,t108549)])
theorem t70513_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,6,0,4,5] [] [] t70513 = true := by
  dsimp only [t70513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108545_ok,t108546_ok,t108547_ok,t108548_ok,t108549_ok]
  decide +kernel
def t70512 : CertTree := (.branch false t108540 [(2,t108541),(5,t108542),(6,t108543),(8,t108544)])
theorem t70512_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,0,6,0,4,5] [] [] t70512 = true := by
  dsimp only [t70512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108540_ok,t108541_ok,t108542_ok,t108543_ok,t108544_ok]
  decide +kernel
def t70511 : CertTree := (.branch false t108535 [(2,t108536),(4,t108537),(5,t108538),(8,t108539)])
theorem t70511_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,6,0,4,5] [] [] t70511 = true := by
  dsimp only [t70511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108535_ok,t108536_ok,t108537_ok,t108538_ok,t108539_ok]
  decide +kernel
def t70510 : CertTree := (.branch false t108530 [(2,t108531),(4,t108532),(6,t108533),(8,t108534)])
theorem t70510_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,6,0,4,5] [] [] t70510 = true := by
  dsimp only [t70510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108530_ok,t108531_ok,t108532_ok,t108533_ok,t108534_ok]
  decide +kernel
def t70509 : CertTree := (.branch false t108525 [(2,t108526),(5,t108527),(6,t108528),(8,t108529)])
theorem t70509_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,0,6,0,4,5] [] [] t70509 = true := by
  dsimp only [t70509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108525_ok,t108526_ok,t108527_ok,t108528_ok,t108529_ok]
  decide +kernel
def t37905 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t37905_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,6,8,4,5] [] [] t37905 = true := by
  decide +kernel
def t37904 : CertTree := (.advance 9 11 t70520)
theorem t37904_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,6,0,4,5] [] [] t37904 = true := by
  dsimp only [t37904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70520_ok]
  decide +kernel
def t37903 : CertTree := (.advance 9 11 t70519)
theorem t37903_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,6,0,4,5] [] [] t37903 = true := by
  dsimp only [t37903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70519_ok]
  decide +kernel
def t37902 : CertTree := (.advance 9 11 t70518)
theorem t37902_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,6,0,4,5] [] [] t37902 = true := by
  dsimp only [t37902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70518_ok]
  decide +kernel
def t37901 : CertTree := (.conflictDup 1 3 9 11)
theorem t37901_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,6,0,4,5] [] [] t37901 = true := by
  decide +kernel
def t37900 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t37900_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,6,0,4,5] [8] [] t37900 = true := by
  decide +kernel
def t37899 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37899_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,6,8,4,5] [] [] t37899 = true := by
  decide +kernel
def t37898 : CertTree := (.advance 9 11 t70517)
theorem t37898_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,6,0,4,5] [] [] t37898 = true := by
  dsimp only [t37898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70517_ok]
  decide +kernel
def t37897 : CertTree := (.advance 9 11 t70516)
theorem t37897_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,6,0,4,5] [] [] t37897 = true := by
  dsimp only [t37897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70516_ok]
  decide +kernel
def t37896 : CertTree := (.advance 9 11 t70515)
theorem t37896_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,6,0,4,5] [] [] t37896 = true := by
  dsimp only [t37896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70515_ok]
  decide +kernel
def t37895 : CertTree := (.conflictDup 1 3 9 11)
theorem t37895_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,6,0,4,5] [] [] t37895 = true := by
  decide +kernel
def t37894 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37894_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,6,0,4,5] [8] [] t37894 = true := by
  decide +kernel
def t37893 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37893_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,6,8,4,5] [] [] t37893 = true := by
  decide +kernel
def t37892 : CertTree := (.advance 9 11 t70514)
theorem t37892_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,6,0,4,5] [] [] t37892 = true := by
  dsimp only [t37892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70514_ok]
  decide +kernel
def t37891 : CertTree := (.advance 9 11 t70513)
theorem t37891_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,6,0,4,5] [] [] t37891 = true := by
  dsimp only [t37891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70513_ok]
  decide +kernel
def t37890 : CertTree := (.advance 9 11 t70512)
theorem t37890_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,6,0,4,5] [] [] t37890 = true := by
  dsimp only [t37890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70512_ok]
  decide +kernel
def t37889 : CertTree := (.conflictDup 1 3 9 11)
theorem t37889_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,6,0,4,5] [] [] t37889 = true := by
  decide +kernel
def t37888 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37888_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,6,0,4,5] [8] [] t37888 = true := by
  decide +kernel
def t37887 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t37887_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,6,8,4,5] [] [] t37887 = true := by
  decide +kernel
def t37886 : CertTree := (.advance 9 11 t70511)
theorem t37886_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,6,0,4,5] [] [] t37886 = true := by
  dsimp only [t37886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70511_ok]
  decide +kernel
def t37885 : CertTree := (.advance 9 11 t70510)
theorem t37885_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,6,0,4,5] [] [] t37885 = true := by
  dsimp only [t37885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70510_ok]
  decide +kernel
def t37884 : CertTree := (.advance 9 11 t70509)
theorem t37884_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,6,0,4,5] [] [] t37884 = true := by
  dsimp only [t37884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70509_ok]
  decide +kernel
def t37883 : CertTree := (.conflictDup 1 3 9 11)
theorem t37883_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,6,0,4,5] [] [] t37883 = true := by
  decide +kernel
def t37882 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37882_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,6,0,4,5] [8] [] t37882 = true := by
  decide +kernel
def t19035 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19035_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,6,7,4,5] [] [] t19035 = true := by
  decide +kernel
def t19034 : CertTree := (.branch false t37900 [(2,t37901),(3,t37902),(4,t37903),(5,t37904),(8,t37905)])
theorem t19034_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,6,0,4,5] [] [] t19034 = true := by
  dsimp only [t19034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37900_ok,t37901_ok,t37902_ok,t37903_ok,t37904_ok,t37905_ok]
  decide +kernel
def t19033 : CertTree := (.branch false t37894 [(2,t37895),(3,t37896),(4,t37897),(6,t37898),(8,t37899)])
theorem t19033_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,6,0,4,5] [] [] t19033 = true := by
  dsimp only [t19033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37894_ok,t37895_ok,t37896_ok,t37897_ok,t37898_ok,t37899_ok]
  decide +kernel
def t19032 : CertTree := (.branch false t37888 [(2,t37889),(3,t37890),(5,t37891),(6,t37892),(8,t37893)])
theorem t19032_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,6,0,4,5] [] [] t19032 = true := by
  dsimp only [t19032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37888_ok,t37889_ok,t37890_ok,t37891_ok,t37892_ok,t37893_ok]
  decide +kernel
def t19031 : CertTree := (.branch false t37882 [(2,t37883),(4,t37884),(5,t37885),(6,t37886),(8,t37887)])
theorem t19031_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,6,0,4,5] [] [] t19031 = true := by
  dsimp only [t19031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37882_ok,t37883_ok,t37884_ok,t37885_ok,t37886_ok,t37887_ok]
  decide +kernel
def t19030 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t19030_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,6,0,4,5] [] [] t19030 = true := by
  decide +kernel
def t19029 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19029_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,6,0,4,5] [7] [] t19029 = true := by
  decide +kernel
def t8842 : CertTree := (.branch false t19029 [(2,t19030),(3,t19031),(4,t19032),(5,t19033),(6,t19034),(8,t19035)])
theorem t8842_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,6,0,4,5] [] [] t8842 = true := by
  dsimp only [t8842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19029_ok,t19030_ok,t19031_ok,t19032_ok,t19033_ok,t19034_ok,t19035_ok]
  decide +kernel
end Pure12L85
