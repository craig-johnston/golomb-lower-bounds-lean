import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210804 : CertTree := (.conflictDup 5 8 8 11)
theorem t210804_ok : checkTreeNode 12 85 17 [1,8,6,13,12,10,7,4,16,3,2] [] [] t210804 = true := by
  decide +kernel
def t210803 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210803_ok : checkTreeNode 12 85 17 [1,8,6,13,12,10,7,4,0,3,2] [16] [] t210803 = true := by
  decide +kernel
def t210802 : CertTree := (.conflictDup 5 8 8 11)
theorem t210802_ok : checkTreeNode 12 85 17 [1,8,6,12,13,10,7,4,16,3,2] [] [] t210802 = true := by
  decide +kernel
def t210801 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210801_ok : checkTreeNode 12 85 17 [1,8,6,12,13,10,7,4,0,3,2] [16] [] t210801 = true := by
  decide +kernel
def t210800 : CertTree := (.conflictDup 4 6 7 10)
theorem t210800_ok : checkTreeNode 12 85 17 [1,8,6,12,10,13,7,4,16,3,2] [] [] t210800 = true := by
  decide +kernel
def t210799 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210799_ok : checkTreeNode 12 85 17 [1,8,6,12,10,13,7,4,0,3,2] [16] [] t210799 = true := by
  decide +kernel
def t209919 : CertTree := (.branch false t210803 [(8,t210804)])
theorem t209919_ok : checkTreeNode 12 85 16 [1,8,6,13,12,10,7,4,0,3,2] [] [] t209919 = true := by
  dsimp only [t209919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210803_ok,t210804_ok]
  decide +kernel
def t209918 : CertTree := (.branch false t210801 [(8,t210802)])
theorem t209918_ok : checkTreeNode 12 85 16 [1,8,6,12,13,10,7,4,0,3,2] [] [] t209918 = true := by
  dsimp only [t209918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210801_ok,t210802_ok]
  decide +kernel
def t209917 : CertTree := (.branch false t210799 [(8,t210800)])
theorem t209917_ok : checkTreeNode 12 85 16 [1,8,6,12,10,13,7,4,0,3,2] [] [] t209917 = true := by
  dsimp only [t209917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210799_ok,t210800_ok]
  decide +kernel
def t206993 : CertTree := (.advance 0 3 t209919)
theorem t206993_ok : checkTreeNode 12 85 15 [1,8,6,13,12,10,7,4,0,3,2] [] [] t206993 = true := by
  dsimp only [t206993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209919_ok]
  decide +kernel
def t206992 : CertTree := (.advance 0 3 t209918)
theorem t206992_ok : checkTreeNode 12 85 15 [1,8,6,12,13,10,7,4,0,3,2] [] [] t206992 = true := by
  dsimp only [t206992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209918_ok]
  decide +kernel
def t206991 : CertTree := (.advance 0 3 t209917)
theorem t206991_ok : checkTreeNode 12 85 15 [1,8,6,12,10,13,7,4,0,3,2] [] [] t206991 = true := by
  dsimp only [t206991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209917_ok]
  decide +kernel
def t206990 : CertTree := (.conflictDup 2 4 8 10)
theorem t206990_ok : checkTreeNode 12 85 15 [1,9,6,11,7,13,8,4,14,3,2] [] [] t206990 = true := by
  decide +kernel
def t206989 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206989_ok : checkTreeNode 12 85 15 [1,9,6,11,7,13,8,4,0,3,2] [14] [] t206989 = true := by
  decide +kernel
def t198415 : CertTree := (.conflictDup 0 3 8 10)
theorem t198415_ok : checkTreeNode 12 85 14 [1,9,6,0,8,12,7,4,13,3,2] [] [] t198415 = true := by
  decide +kernel
def t198414 : CertTree := (.conflictDup 2 4 5 7)
theorem t198414_ok : checkTreeNode 12 85 14 [1,9,6,13,8,12,7,4,0,3,2] [] [] t198414 = true := by
  decide +kernel
def t198413 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198413_ok : checkTreeNode 12 85 14 [1,9,6,0,8,12,7,4,0,3,2] [13] [] t198413 = true := by
  decide +kernel
def t198412 : CertTree := (.conflictDup 2 4 8 11)
theorem t198412_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,7,4,13,3,2] [] [] t198412 = true := by
  decide +kernel
def t198411 : CertTree := (.conflictDup 3 5 5 7)
theorem t198411_ok : checkTreeNode 12 85 14 [1,9,6,12,8,13,7,4,0,3,2] [] [] t198411 = true := by
  decide +kernel
def t198410 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198410_ok : checkTreeNode 12 85 14 [1,9,6,12,8,0,7,4,0,3,2] [13] [] t198410 = true := by
  decide +kernel
def t198409 : CertTree := (.conflictDup 0 3 8 10)
theorem t198409_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,7,4,13,3,2] [] [] t198409 = true := by
  decide +kernel
def t198408 : CertTree := (.conflictDup 0 4 5 8)
theorem t198408_ok : checkTreeNode 12 85 14 [1,9,6,8,12,13,7,4,0,3,2] [] [] t198408 = true := by
  decide +kernel
def t198407 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198407_ok : checkTreeNode 12 85 14 [1,9,6,8,12,0,7,4,0,3,2] [13] [] t198407 = true := by
  decide +kernel
def t198406 : CertTree := (.conflictDup 4 6 7 11)
theorem t198406_ok : checkTreeNode 12 85 14 [1,8,6,0,12,10,7,4,13,3,2] [] [] t198406 = true := by
  decide +kernel
def t198405 : CertTree := (.advance 1 3 t206993)
theorem t198405_ok : checkTreeNode 12 85 14 [1,8,6,13,12,10,7,4,0,3,2] [] [] t198405 = true := by
  dsimp only [t198405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206993_ok]
  decide +kernel
def t198404 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198404_ok : checkTreeNode 12 85 14 [1,8,6,0,12,10,7,4,0,3,2] [13] [] t198404 = true := by
  decide +kernel
def t198403 : CertTree := (.conflictDup 2 4 8 11)
theorem t198403_ok : checkTreeNode 12 85 14 [1,8,6,12,0,10,7,4,13,3,2] [] [] t198403 = true := by
  decide +kernel
def t198402 : CertTree := (.advance 1 3 t206992)
theorem t198402_ok : checkTreeNode 12 85 14 [1,8,6,12,13,10,7,4,0,3,2] [] [] t198402 = true := by
  dsimp only [t198402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206992_ok]
  decide +kernel
def t198401 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198401_ok : checkTreeNode 12 85 14 [1,8,6,12,0,10,7,4,0,3,2] [13] [] t198401 = true := by
  decide +kernel
def t198400 : CertTree := (.conflictDup 4 6 7 11)
theorem t198400_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,7,4,13,3,2] [] [] t198400 = true := by
  decide +kernel
def t198399 : CertTree := (.conflictDup 3 5 5 8)
theorem t198399_ok : checkTreeNode 12 85 14 [1,8,6,13,10,12,7,4,0,3,2] [] [] t198399 = true := by
  decide +kernel
def t198398 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198398_ok : checkTreeNode 12 85 14 [1,8,6,0,10,12,7,4,0,3,2] [13] [] t198398 = true := by
  decide +kernel
def t198397 : CertTree := (.conflictDup 2 4 8 11)
theorem t198397_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,7,4,13,3,2] [] [] t198397 = true := by
  decide +kernel
def t198396 : CertTree := (.advance 1 3 t206991)
theorem t198396_ok : checkTreeNode 12 85 14 [1,8,6,12,10,13,7,4,0,3,2] [] [] t198396 = true := by
  dsimp only [t198396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206991_ok]
  decide +kernel
def t198395 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198395_ok : checkTreeNode 12 85 14 [1,8,6,12,10,0,7,4,0,3,2] [13] [] t198395 = true := by
  decide +kernel
def t198394 : CertTree := (.conflictDup 2 4 8 10)
theorem t198394_ok : checkTreeNode 12 85 14 [1,8,6,10,0,12,7,4,13,3,2] [] [] t198394 = true := by
  decide +kernel
def t198393 : CertTree := (.conflictDup 3 5 5 8)
theorem t198393_ok : checkTreeNode 12 85 14 [1,8,6,10,13,12,7,4,0,3,2] [] [] t198393 = true := by
  decide +kernel
def t198392 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t198392_ok : checkTreeNode 12 85 14 [1,8,6,10,0,12,7,4,0,3,2] [13] [] t198392 = true := by
  decide +kernel
def t198391 : CertTree := (.conflictDup 2 4 8 10)
theorem t198391_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,7,4,13,3,2] [] [] t198391 = true := by
  decide +kernel
def t198390 : CertTree := (.conflictDup 1 4 5 8)
theorem t198390_ok : checkTreeNode 12 85 14 [1,8,6,10,12,13,7,4,0,3,2] [] [] t198390 = true := by
  decide +kernel
def t198389 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198389_ok : checkTreeNode 12 85 14 [1,8,6,10,12,0,7,4,0,3,2] [13] [] t198389 = true := by
  decide +kernel
def t198388 : CertTree := (.conflictDup 4 6 8 11)
theorem t198388_ok : checkTreeNode 12 85 14 [1,9,6,0,7,11,8,4,13,3,2] [] [] t198388 = true := by
  decide +kernel
def t198387 : CertTree := (.conflictDup 2 4 5 7)
theorem t198387_ok : checkTreeNode 12 85 14 [1,9,6,13,7,11,8,4,0,3,2] [] [] t198387 = true := by
  decide +kernel
def t198386 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198386_ok : checkTreeNode 12 85 14 [1,9,6,0,7,11,8,4,0,3,2] [13] [] t198386 = true := by
  decide +kernel
def t198385 : CertTree := (.conflictDup 3 5 8 11)
theorem t198385_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,8,4,13,3,2] [] [] t198385 = true := by
  decide +kernel
def t198384 : CertTree := (.branch false t206989 [(8,t206990)])
theorem t198384_ok : checkTreeNode 12 85 14 [1,9,6,11,7,13,8,4,0,3,2] [] [] t198384 = true := by
  dsimp only [t198384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206989_ok,t206990_ok]
  decide +kernel
def t198383 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198383_ok : checkTreeNode 12 85 14 [1,9,6,11,7,0,8,4,0,3,2] [13] [] t198383 = true := by
  decide +kernel
def t179278 : CertTree := (.conflictDup 3 5 8 11)
theorem t179278_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,9,4,12,3,2] [] [] t179278 = true := by
  decide +kernel
def t179277 : CertTree := (.conflictDup 1 3 5 7)
theorem t179277_ok : checkTreeNode 12 85 13 [1,7,12,6,11,10,9,4,0,3,2] [] [] t179277 = true := by
  decide +kernel
def t179276 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179276_ok : checkTreeNode 12 85 13 [1,7,0,6,11,10,9,4,0,3,2] [12] [] t179276 = true := by
  decide +kernel
def t179275 : CertTree := (.conflictDup 4 6 7 11)
theorem t179275_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,9,4,12,3,2] [] [] t179275 = true := by
  decide +kernel
def t179274 : CertTree := (.conflictDup 0 3 5 7)
theorem t179274_ok : checkTreeNode 12 85 13 [1,7,12,6,10,11,9,4,0,3,2] [] [] t179274 = true := by
  decide +kernel
def t179273 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179273_ok : checkTreeNode 12 85 13 [1,7,0,6,10,11,9,4,0,3,2] [12] [] t179273 = true := by
  decide +kernel
def t179272 : CertTree := (.conflictDup 2 4 8 11)
theorem t179272_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,9,4,12,3,2] [] [] t179272 = true := by
  decide +kernel
def t179271 : CertTree := (.conflictDup 0 4 5 8)
theorem t179271_ok : checkTreeNode 12 85 13 [1,7,11,6,10,12,9,4,0,3,2] [] [] t179271 = true := by
  decide +kernel
def t179270 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179270_ok : checkTreeNode 12 85 13 [1,7,11,6,10,0,9,4,0,3,2] [12] [] t179270 = true := by
  decide +kernel
def t179269 : CertTree := (.conflictDup 3 5 8 11)
theorem t179269_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,10,4,12,3,2] [] [] t179269 = true := by
  decide +kernel
def t179268 : CertTree := (.conflictDup 1 3 5 7)
theorem t179268_ok : checkTreeNode 12 85 13 [1,7,12,6,11,9,10,4,0,3,2] [] [] t179268 = true := by
  decide +kernel
def t179267 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179267_ok : checkTreeNode 12 85 13 [1,7,0,6,11,9,10,4,0,3,2] [12] [] t179267 = true := by
  decide +kernel
def t179266 : CertTree := (.conflictDup 6 8 8 10)
theorem t179266_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,11,4,12,3,2] [] [] t179266 = true := by
  decide +kernel
def t179265 : CertTree := (.conflictDup 0 3 5 7)
theorem t179265_ok : checkTreeNode 12 85 13 [1,7,12,6,10,9,11,4,0,3,2] [] [] t179265 = true := by
  decide +kernel
def t179264 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179264_ok : checkTreeNode 12 85 13 [1,7,0,6,10,9,11,4,0,3,2] [12] [] t179264 = true := by
  decide +kernel
def t179263 : CertTree := (.conflictDup 3 5 8 10)
theorem t179263_ok : checkTreeNode 12 85 13 [1,7,0,6,9,11,10,4,12,3,2] [] [] t179263 = true := by
  decide +kernel
def t179262 : CertTree := (.conflictDup 1 4 5 8)
theorem t179262_ok : checkTreeNode 12 85 13 [1,7,12,6,9,11,10,4,0,3,2] [] [] t179262 = true := by
  decide +kernel
def t179261 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179261_ok : checkTreeNode 12 85 13 [1,7,0,6,9,11,10,4,0,3,2] [12] [] t179261 = true := by
  decide +kernel
def t179260 : CertTree := (.conflictDup 2 4 8 11)
theorem t179260_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,10,4,12,3,2] [] [] t179260 = true := by
  decide +kernel
def t179259 : CertTree := (.conflictDup 2 5 5 8)
theorem t179259_ok : checkTreeNode 12 85 13 [1,7,11,6,9,12,10,4,0,3,2] [] [] t179259 = true := by
  decide +kernel
def t179258 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179258_ok : checkTreeNode 12 85 13 [1,7,11,6,9,0,10,4,0,3,2] [12] [] t179258 = true := by
  decide +kernel
def t179257 : CertTree := (.conflictDup 1 3 8 11)
theorem t179257_ok : checkTreeNode 12 85 13 [1,7,10,6,9,11,0,4,12,3,2] [] [] t179257 = true := by
  decide +kernel
def t179256 : CertTree := (.conflictDup 2 4 6 8)
theorem t179256_ok : checkTreeNode 12 85 13 [1,7,10,6,9,11,12,4,0,3,2] [] [] t179256 = true := by
  decide +kernel
def t179255 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179255_ok : checkTreeNode 12 85 13 [1,7,10,6,9,11,0,4,0,3,2] [12] [] t179255 = true := by
  decide +kernel
def t179254 : CertTree := (.conflictDup 0 3 8 11)
theorem t179254_ok : checkTreeNode 12 85 13 [1,7,9,6,0,11,10,4,12,3,2] [] [] t179254 = true := by
  decide +kernel
def t179253 : CertTree := (.conflictDup 0 4 4 6)
theorem t179253_ok : checkTreeNode 12 85 13 [1,7,9,6,12,11,10,4,0,3,2] [] [] t179253 = true := by
  decide +kernel
def t179252 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t179252_ok : checkTreeNode 12 85 13 [1,7,9,6,0,11,10,4,0,3,2] [12] [] t179252 = true := by
  decide +kernel
def t179251 : CertTree := (.conflictDup 1 3 8 10)
theorem t179251_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,7,4,12,3,2] [] [] t179251 = true := by
  decide +kernel
def t179250 : CertTree := (.branch false t198413 [(3,t198414),(8,t198415)])
theorem t179250_ok : checkTreeNode 12 85 13 [1,9,6,0,8,12,7,4,0,3,2] [] [] t179250 = true := by
  dsimp only [t179250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198413_ok,t198414_ok,t198415_ok]
  decide +kernel
def t179249 : CertTree := (.branch false t198410 [(5,t198411),(8,t198412)])
theorem t179249_ok : checkTreeNode 12 85 13 [1,9,6,12,8,0,7,4,0,3,2] [] [] t179249 = true := by
  dsimp only [t179249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198410_ok,t198411_ok,t198412_ok]
  decide +kernel
def t179248 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179248_ok : checkTreeNode 12 85 13 [1,9,6,0,8,0,7,4,0,3,2] [12] [] t179248 = true := by
  decide +kernel
def t179247 : CertTree := (.conflictDup 1 3 8 10)
theorem t179247_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,7,4,12,3,2] [] [] t179247 = true := by
  decide +kernel
def t179246 : CertTree := (.conflictDup 1 4 5 8)
theorem t179246_ok : checkTreeNode 12 85 13 [1,9,6,8,0,12,7,4,0,3,2] [] [] t179246 = true := by
  decide +kernel
def t179245 : CertTree := (.branch false t198407 [(5,t198408),(8,t198409)])
theorem t179245_ok : checkTreeNode 12 85 13 [1,9,6,8,12,0,7,4,0,3,2] [] [] t179245 = true := by
  dsimp only [t179245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198407_ok,t198408_ok,t198409_ok]
  decide +kernel
def t179244 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179244_ok : checkTreeNode 12 85 13 [1,9,6,8,0,0,7,4,0,3,2] [12] [] t179244 = true := by
  decide +kernel
def t179243 : CertTree := (.conflictDup 5 7 8 11)
theorem t179243_ok : checkTreeNode 12 85 13 [1,8,6,0,0,10,7,4,12,3,2] [] [] t179243 = true := by
  decide +kernel
def t179242 : CertTree := (.branch false t198404 [(3,t198405),(8,t198406)])
theorem t179242_ok : checkTreeNode 12 85 13 [1,8,6,0,12,10,7,4,0,3,2] [] [] t179242 = true := by
  dsimp only [t179242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198404_ok,t198405_ok,t198406_ok]
  decide +kernel
def t179241 : CertTree := (.branch false t198401 [(4,t198402),(8,t198403)])
theorem t179241_ok : checkTreeNode 12 85 13 [1,8,6,12,0,10,7,4,0,3,2] [] [] t179241 = true := by
  dsimp only [t179241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198401_ok,t198402_ok,t198403_ok]
  decide +kernel
def t179240 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t179240_ok : checkTreeNode 12 85 13 [1,8,6,0,0,10,7,4,0,3,2] [12] [] t179240 = true := by
  decide +kernel
def t179239 : CertTree := (.conflictDup 0 3 8 10)
theorem t179239_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,7,4,12,3,2] [] [] t179239 = true := by
  decide +kernel
def t179238 : CertTree := (.branch false t198398 [(3,t198399),(8,t198400)])
theorem t179238_ok : checkTreeNode 12 85 13 [1,8,6,0,10,12,7,4,0,3,2] [] [] t179238 = true := by
  dsimp only [t179238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198398_ok,t198399_ok,t198400_ok]
  decide +kernel
def t179237 : CertTree := (.branch false t198395 [(5,t198396),(8,t198397)])
theorem t179237_ok : checkTreeNode 12 85 13 [1,8,6,12,10,0,7,4,0,3,2] [] [] t179237 = true := by
  dsimp only [t179237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198395_ok,t198396_ok,t198397_ok]
  decide +kernel
def t179236 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t179236_ok : checkTreeNode 12 85 13 [1,8,6,0,10,0,7,4,0,3,2] [12] [] t179236 = true := by
  decide +kernel
def t179235 : CertTree := (.conflictDup 0 3 8 10)
theorem t179235_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,7,4,12,3,2] [] [] t179235 = true := by
  decide +kernel
def t179234 : CertTree := (.branch false t198392 [(4,t198393),(8,t198394)])
theorem t179234_ok : checkTreeNode 12 85 13 [1,8,6,10,0,12,7,4,0,3,2] [] [] t179234 = true := by
  dsimp only [t179234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198392_ok,t198393_ok,t198394_ok]
  decide +kernel
def t179233 : CertTree := (.branch false t198389 [(5,t198390),(8,t198391)])
theorem t179233_ok : checkTreeNode 12 85 13 [1,8,6,10,12,0,7,4,0,3,2] [] [] t179233 = true := by
  dsimp only [t179233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198389_ok,t198390_ok,t198391_ok]
  decide +kernel
def t179232 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t179232_ok : checkTreeNode 12 85 13 [1,8,6,10,0,0,7,4,0,3,2] [12] [] t179232 = true := by
  decide +kernel
def t179231 : CertTree := (.conflictDup 1 3 8 10)
theorem t179231_ok : checkTreeNode 12 85 13 [1,9,6,8,11,7,0,4,12,3,2] [] [] t179231 = true := by
  decide +kernel
def t179230 : CertTree := (.conflictDup 0 3 6 8)
theorem t179230_ok : checkTreeNode 12 85 13 [1,9,6,8,11,7,12,4,0,3,2] [] [] t179230 = true := by
  decide +kernel
def t179229 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179229_ok : checkTreeNode 12 85 13 [1,9,6,8,11,7,0,4,0,3,2] [12] [] t179229 = true := by
  decide +kernel
def t179228 : CertTree := (.conflictDup 0 3 8 10)
theorem t179228_ok : checkTreeNode 12 85 13 [1,8,6,10,11,7,0,4,12,3,2] [] [] t179228 = true := by
  decide +kernel
def t179227 : CertTree := (.conflictDup 2 4 6 8)
theorem t179227_ok : checkTreeNode 12 85 13 [1,8,6,10,11,7,12,4,0,3,2] [] [] t179227 = true := by
  decide +kernel
def t179226 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179226_ok : checkTreeNode 12 85 13 [1,8,6,10,11,7,0,4,0,3,2] [12] [] t179226 = true := by
  decide +kernel
def t179225 : CertTree := (.branch false t198386 [(3,t198387),(8,t198388)])
theorem t179225_ok : checkTreeNode 12 85 13 [1,9,6,0,7,11,8,4,0,3,2] [] [] t179225 = true := by
  dsimp only [t179225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198386_ok,t198387_ok,t198388_ok]
  decide +kernel
def t179224 : CertTree := (.branch false t198383 [(5,t198384),(8,t198385)])
theorem t179224_ok : checkTreeNode 12 85 13 [1,9,6,11,7,0,8,4,0,3,2] [] [] t179224 = true := by
  dsimp only [t179224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198383_ok,t198384_ok,t198385_ok]
  decide +kernel
def t179223 : CertTree := (.conflictDup 0 3 8 11)
theorem t179223_ok : checkTreeNode 12 85 13 [1,10,6,8,7,0,9,4,12,3,2] [] [] t179223 = true := by
  decide +kernel
def t179222 : CertTree := (.conflictDup 0 4 5 8)
theorem t179222_ok : checkTreeNode 12 85 13 [1,10,6,8,7,12,9,4,0,3,2] [] [] t179222 = true := by
  decide +kernel
def t179221 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179221_ok : checkTreeNode 12 85 13 [1,10,6,8,7,0,9,4,0,3,2] [12] [] t179221 = true := by
  decide +kernel
def t179220 : CertTree := (.conflictDup 3 5 8 11)
theorem t179220_ok : checkTreeNode 12 85 13 [1,8,6,10,7,11,0,4,12,3,2] [] [] t179220 = true := by
  decide +kernel
def t179219 : CertTree := (.conflictDup 2 4 6 8)
theorem t179219_ok : checkTreeNode 12 85 13 [1,8,6,10,7,11,12,4,0,3,2] [] [] t179219 = true := by
  decide +kernel
def t179218 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179218_ok : checkTreeNode 12 85 13 [1,8,6,10,7,11,0,4,0,3,2] [12] [] t179218 = true := by
  decide +kernel
def t146786 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t146786_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,9,4,11,3,2] [] [] t146786 = true := by
  decide +kernel
def t146785 : CertTree := (.branch false t179276 [(2,t179277),(8,t179278)])
theorem t146785_ok : checkTreeNode 12 85 12 [1,7,0,6,11,10,9,4,0,3,2] [] [] t146785 = true := by
  dsimp only [t146785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179276_ok,t179277_ok,t179278_ok]
  decide +kernel
def t146784 : CertTree := (.conflictDup 0 3 5 7)
theorem t146784_ok : checkTreeNode 12 85 12 [1,7,11,6,0,10,9,4,0,3,2] [] [] t146784 = true := by
  decide +kernel
def t146783 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146783_ok : checkTreeNode 12 85 12 [1,7,0,6,0,10,9,4,0,3,2] [11] [] t146783 = true := by
  decide +kernel
def t146782 : CertTree := (.conflictDup 3 5 8 11)
theorem t146782_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,9,4,11,3,2] [] [] t146782 = true := by
  decide +kernel
def t146781 : CertTree := (.branch false t179273 [(2,t179274),(8,t179275)])
theorem t146781_ok : checkTreeNode 12 85 12 [1,7,0,6,10,11,9,4,0,3,2] [] [] t146781 = true := by
  dsimp only [t146781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179273_ok,t179274_ok,t179275_ok]
  decide +kernel
def t146780 : CertTree := (.branch false t179270 [(5,t179271),(8,t179272)])
theorem t146780_ok : checkTreeNode 12 85 12 [1,7,11,6,10,0,9,4,0,3,2] [] [] t146780 = true := by
  dsimp only [t146780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179270_ok,t179271_ok,t179272_ok]
  decide +kernel
def t146779 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146779_ok : checkTreeNode 12 85 12 [1,7,0,6,10,0,9,4,0,3,2] [11] [] t146779 = true := by
  decide +kernel
def t146778 : CertTree := (.conflictDup 2 4 8 11)
theorem t146778_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,9,4,11,3,2] [] [] t146778 = true := by
  decide +kernel
def t146777 : CertTree := (.conflictDup 0 4 5 8)
theorem t146777_ok : checkTreeNode 12 85 12 [1,7,10,6,0,11,9,4,0,3,2] [] [] t146777 = true := by
  decide +kernel
def t146776 : CertTree := (.conflictDup 1 3 3 5)
theorem t146776_ok : checkTreeNode 12 85 12 [1,7,10,6,11,0,9,4,0,3,2] [] [] t146776 = true := by
  decide +kernel
def t146775 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146775_ok : checkTreeNode 12 85 12 [1,7,10,6,0,0,9,4,0,3,2] [11] [] t146775 = true := by
  decide +kernel
def t146774 : CertTree := (.conflictDup 6 8 8 10)
theorem t146774_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,10,4,11,3,2] [] [] t146774 = true := by
  decide +kernel
def t146773 : CertTree := (.branch false t179267 [(2,t179268),(8,t179269)])
theorem t146773_ok : checkTreeNode 12 85 12 [1,7,0,6,11,9,10,4,0,3,2] [] [] t146773 = true := by
  dsimp only [t146773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179267_ok,t179268_ok,t179269_ok]
  decide +kernel
def t146772 : CertTree := (.conflictDup 0 3 5 7)
theorem t146772_ok : checkTreeNode 12 85 12 [1,7,11,6,0,9,10,4,0,3,2] [] [] t146772 = true := by
  decide +kernel
def t146771 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t146771_ok : checkTreeNode 12 85 12 [1,7,0,6,0,9,10,4,0,3,2] [11] [] t146771 = true := by
  decide +kernel
def t146770 : CertTree := (.conflictDup 3 5 8 11)
theorem t146770_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,0,4,11,3,2] [] [] t146770 = true := by
  decide +kernel
def t146769 : CertTree := (.branch false t179264 [(2,t179265),(8,t179266)])
theorem t146769_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,11,4,0,3,2] [] [] t146769 = true := by
  dsimp only [t146769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179264_ok,t179265_ok,t179266_ok]
  decide +kernel
def t146768 : CertTree := (.conflictDup 0 3 4 6)
theorem t146768_ok : checkTreeNode 12 85 12 [1,7,11,6,10,9,0,4,0,3,2] [] [] t146768 = true := by
  decide +kernel
def t146767 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146767_ok : checkTreeNode 12 85 12 [1,7,0,6,10,9,0,4,0,3,2] [11] [] t146767 = true := by
  decide +kernel
def t146766 : CertTree := (.conflictDup 2 4 8 11)
theorem t146766_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,0,4,11,3,2] [] [] t146766 = true := by
  decide +kernel
def t146765 : CertTree := (.conflictDup 0 4 5 8)
theorem t146765_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,11,4,0,3,2] [] [] t146765 = true := by
  decide +kernel
def t146764 : CertTree := (.conflictDup 1 3 3 5)
theorem t146764_ok : checkTreeNode 12 85 12 [1,7,10,6,11,9,0,4,0,3,2] [] [] t146764 = true := by
  decide +kernel
def t146763 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146763_ok : checkTreeNode 12 85 12 [1,7,10,6,0,9,0,4,0,3,2] [11] [] t146763 = true := by
  decide +kernel
def t146762 : CertTree := (.conflictDup 6 8 8 10)
theorem t146762_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,10,4,11,3,2] [] [] t146762 = true := by
  decide +kernel
def t146761 : CertTree := (.branch false t179261 [(2,t179262),(8,t179263)])
theorem t146761_ok : checkTreeNode 12 85 12 [1,7,0,6,9,11,10,4,0,3,2] [] [] t146761 = true := by
  dsimp only [t146761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179261_ok,t179262_ok,t179263_ok]
  decide +kernel
def t146760 : CertTree := (.branch false t179258 [(5,t179259),(8,t179260)])
theorem t146760_ok : checkTreeNode 12 85 12 [1,7,11,6,9,0,10,4,0,3,2] [] [] t146760 = true := by
  dsimp only [t146760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179258_ok,t179259_ok,t179260_ok]
  decide +kernel
def t146759 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t146759_ok : checkTreeNode 12 85 12 [1,7,0,6,9,0,10,4,0,3,2] [11] [] t146759 = true := by
  decide +kernel
def t146758 : CertTree := (.conflictDup 3 5 7 9)
theorem t146758_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,0,4,11,3,2] [] [] t146758 = true := by
  decide +kernel
def t146757 : CertTree := (.conflictDup 3 5 6 8)
theorem t146757_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,11,4,0,3,2] [] [] t146757 = true := by
  decide +kernel
def t146756 : CertTree := (.conflictDup 0 3 4 6)
theorem t146756_ok : checkTreeNode 12 85 12 [1,7,11,6,9,10,0,4,0,3,2] [] [] t146756 = true := by
  decide +kernel
def t146755 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t146755_ok : checkTreeNode 12 85 12 [1,7,0,6,9,10,0,4,0,3,2] [11] [] t146755 = true := by
  decide +kernel
def t146754 : CertTree := (.conflictDup 2 4 8 11)
theorem t146754_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,0,4,11,3,2] [] [] t146754 = true := by
  decide +kernel
def t146753 : CertTree := (.conflictDup 3 5 6 8)
theorem t146753_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,11,4,0,3,2] [] [] t146753 = true := by
  decide +kernel
def t146752 : CertTree := (.branch false t179255 [(6,t179256),(8,t179257)])
theorem t146752_ok : checkTreeNode 12 85 12 [1,7,10,6,9,11,0,4,0,3,2] [] [] t146752 = true := by
  dsimp only [t146752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179255_ok,t179256_ok,t179257_ok]
  decide +kernel
def t146751 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146751_ok : checkTreeNode 12 85 12 [1,7,10,6,9,0,0,4,0,3,2] [11] [] t146751 = true := by
  decide +kernel
def t146750 : CertTree := (.conflictDup 1 3 8 11)
theorem t146750_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,10,4,11,3,2] [] [] t146750 = true := by
  decide +kernel
def t146749 : CertTree := (.branch false t179252 [(4,t179253),(8,t179254)])
theorem t146749_ok : checkTreeNode 12 85 12 [1,7,9,6,0,11,10,4,0,3,2] [] [] t146749 = true := by
  dsimp only [t146749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179252_ok,t179253_ok,t179254_ok]
  decide +kernel
def t146748 : CertTree := (.conflictDup 0 3 3 5)
theorem t146748_ok : checkTreeNode 12 85 12 [1,7,9,6,11,0,10,4,0,3,2] [] [] t146748 = true := by
  decide +kernel
def t146747 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146747_ok : checkTreeNode 12 85 12 [1,7,9,6,0,0,10,4,0,3,2] [11] [] t146747 = true := by
  decide +kernel
def t146746 : CertTree := (.conflictDup 1 3 8 11)
theorem t146746_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,0,4,11,3,2] [] [] t146746 = true := by
  decide +kernel
def t146745 : CertTree := (.conflictDup 2 4 6 8)
theorem t146745_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,11,4,0,3,2] [] [] t146745 = true := by
  decide +kernel
def t146744 : CertTree := (.conflictDup 0 3 3 5)
theorem t146744_ok : checkTreeNode 12 85 12 [1,7,9,6,11,10,0,4,0,3,2] [] [] t146744 = true := by
  decide +kernel
def t146743 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146743_ok : checkTreeNode 12 85 12 [1,7,9,6,0,10,0,4,0,3,2] [11] [] t146743 = true := by
  decide +kernel
def t146742 : CertTree := (.branch false t179248 [(3,t179249),(5,t179250),(8,t179251)])
theorem t146742_ok : checkTreeNode 12 85 12 [1,9,6,0,8,0,7,4,0,3,2] [] [] t146742 = true := by
  dsimp only [t146742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179248_ok,t179249_ok,t179250_ok,t179251_ok]
  decide +kernel
def t146741 : CertTree := (.branch false t179244 [(4,t179245),(5,t179246),(8,t179247)])
theorem t146741_ok : checkTreeNode 12 85 12 [1,9,6,8,0,0,7,4,0,3,2] [] [] t146741 = true := by
  dsimp only [t146741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179244_ok,t179245_ok,t179246_ok,t179247_ok]
  decide +kernel
def t146740 : CertTree := (.branch false t179240 [(3,t179241),(4,t179242),(8,t179243)])
theorem t146740_ok : checkTreeNode 12 85 12 [1,8,6,0,0,10,7,4,0,3,2] [] [] t146740 = true := by
  dsimp only [t146740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179240_ok,t179241_ok,t179242_ok,t179243_ok]
  decide +kernel
def t146739 : CertTree := (.branch false t179236 [(3,t179237),(5,t179238),(8,t179239)])
theorem t146739_ok : checkTreeNode 12 85 12 [1,8,6,0,10,0,7,4,0,3,2] [] [] t146739 = true := by
  dsimp only [t146739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179236_ok,t179237_ok,t179238_ok,t179239_ok]
  decide +kernel
def t146738 : CertTree := (.branch false t179232 [(4,t179233),(5,t179234),(8,t179235)])
theorem t146738_ok : checkTreeNode 12 85 12 [1,8,6,10,0,0,7,4,0,3,2] [] [] t146738 = true := by
  dsimp only [t146738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179232_ok,t179233_ok,t179234_ok,t179235_ok]
  decide +kernel
def t146737 : CertTree := (.conflictDup 5 7 8 11)
theorem t146737_ok : checkTreeNode 12 85 12 [1,0,6,8,10,7,9,4,11,3,2] [] [] t146737 = true := by
  decide +kernel
def t146736 : CertTree := (.conflictDup 0 4 4 7)
theorem t146736_ok : checkTreeNode 12 85 12 [1,11,6,8,10,7,9,4,0,3,2] [] [] t146736 = true := by
  decide +kernel
def t146735 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t146735_ok : checkTreeNode 12 85 12 [1,0,6,8,10,7,9,4,0,3,2] [11] [] t146735 = true := by
  decide +kernel
def t146734 : CertTree := (.conflictDup 0 3 8 11)
theorem t146734_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,0,4,11,3,2] [] [] t146734 = true := by
  decide +kernel
def t146733 : CertTree := (.conflictDup 1 3 6 8)
theorem t146733_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,11,4,0,3,2] [] [] t146733 = true := by
  decide +kernel
def t146732 : CertTree := (.branch false t179229 [(6,t179230),(8,t179231)])
theorem t146732_ok : checkTreeNode 12 85 12 [1,9,6,8,11,7,0,4,0,3,2] [] [] t146732 = true := by
  dsimp only [t146732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179229_ok,t179230_ok,t179231_ok]
  decide +kernel
def t146731 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146731_ok : checkTreeNode 12 85 12 [1,9,6,8,0,7,0,4,0,3,2] [11] [] t146731 = true := by
  decide +kernel
def t146730 : CertTree := (.conflictDup 1 3 8 10)
theorem t146730_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,0,4,11,3,2] [] [] t146730 = true := by
  decide +kernel
def t146729 : CertTree := (.conflictDup 0 3 6 8)
theorem t146729_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,11,4,0,3,2] [] [] t146729 = true := by
  decide +kernel
def t146728 : CertTree := (.conflictDup 2 4 4 6)
theorem t146728_ok : checkTreeNode 12 85 12 [1,8,6,11,10,7,0,4,0,3,2] [] [] t146728 = true := by
  decide +kernel
def t146727 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146727_ok : checkTreeNode 12 85 12 [1,8,6,0,10,7,0,4,0,3,2] [11] [] t146727 = true := by
  decide +kernel
def t146726 : CertTree := (.conflictDup 2 4 8 11)
theorem t146726_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,0,4,11,3,2] [] [] t146726 = true := by
  decide +kernel
def t146725 : CertTree := (.conflictDup 0 3 6 8)
theorem t146725_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,11,4,0,3,2] [] [] t146725 = true := by
  decide +kernel
def t146724 : CertTree := (.branch false t179226 [(6,t179227),(8,t179228)])
theorem t146724_ok : checkTreeNode 12 85 12 [1,8,6,10,11,7,0,4,0,3,2] [] [] t146724 = true := by
  dsimp only [t146724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179226_ok,t179227_ok,t179228_ok]
  decide +kernel
def t146723 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146723_ok : checkTreeNode 12 85 12 [1,8,6,10,0,7,0,4,0,3,2] [11] [] t146723 = true := by
  decide +kernel
def t146722 : CertTree := (.conflictDup 0 3 8 11)
theorem t146722_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,8,4,11,3,2] [] [] t146722 = true := by
  decide +kernel
def t146721 : CertTree := (.advance 6 8 t179225)
theorem t146721_ok : checkTreeNode 12 85 12 [1,9,6,0,7,11,8,4,0,3,2] [] [] t146721 = true := by
  dsimp only [t146721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179225_ok]
  decide +kernel
def t146720 : CertTree := (.advance 6 8 t179224)
theorem t146720_ok : checkTreeNode 12 85 12 [1,9,6,11,7,0,8,4,0,3,2] [] [] t146720 = true := by
  dsimp only [t146720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179224_ok]
  decide +kernel
def t146719 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146719_ok : checkTreeNode 12 85 12 [1,9,6,0,7,0,8,4,0,3,2] [11] [] t146719 = true := by
  decide +kernel
def t146718 : CertTree := (.branch false t179221 [(5,t179222),(8,t179223)])
theorem t146718_ok : checkTreeNode 12 85 12 [1,10,6,8,7,0,9,4,0,3,2] [] [] t146718 = true := by
  dsimp only [t146718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179221_ok,t179222_ok,t179223_ok]
  decide +kernel
def t146717 : CertTree := (.conflictDup 1 3 8 10)
theorem t146717_ok : checkTreeNode 12 85 12 [1,8,6,0,7,10,0,4,11,3,2] [] [] t146717 = true := by
  decide +kernel
def t146716 : CertTree := (.conflictDup 0 3 6 8)
theorem t146716_ok : checkTreeNode 12 85 12 [1,8,6,0,7,10,11,4,0,3,2] [] [] t146716 = true := by
  decide +kernel
def t146715 : CertTree := (.conflictDup 2 4 4 6)
theorem t146715_ok : checkTreeNode 12 85 12 [1,8,6,11,7,10,0,4,0,3,2] [] [] t146715 = true := by
  decide +kernel
def t146714 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146714_ok : checkTreeNode 12 85 12 [1,8,6,0,7,10,0,4,0,3,2] [11] [] t146714 = true := by
  decide +kernel
def t146713 : CertTree := (.conflictDup 2 4 8 11)
theorem t146713_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,0,4,11,3,2] [] [] t146713 = true := by
  decide +kernel
def t146712 : CertTree := (.conflictDup 0 3 6 8)
theorem t146712_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,11,4,0,3,2] [] [] t146712 = true := by
  decide +kernel
def t146711 : CertTree := (.branch false t179218 [(6,t179219),(8,t179220)])
theorem t146711_ok : checkTreeNode 12 85 12 [1,8,6,10,7,11,0,4,0,3,2] [] [] t146711 = true := by
  dsimp only [t146711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179218_ok,t179219_ok,t179220_ok]
  decide +kernel
def t146710 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146710_ok : checkTreeNode 12 85 12 [1,8,6,10,7,0,0,4,0,3,2] [11] [] t146710 = true := by
  decide +kernel
def t106941 : CertTree := (.conflictDup 6 8 8 10)
theorem t106941_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,9,4,10,3,2] [] [] t106941 = true := by
  decide +kernel
def t106940 : CertTree := (.branch false t146783 [(2,t146784),(4,t146785),(8,t146786)])
theorem t106940_ok : checkTreeNode 12 85 11 [1,7,0,6,0,10,9,4,0,3,2] [] [] t106940 = true := by
  dsimp only [t106940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146783_ok,t146784_ok,t146785_ok,t146786_ok]
  decide +kernel
def t106939 : CertTree := (.branch false t146779 [(2,t146780),(5,t146781),(8,t146782)])
theorem t106939_ok : checkTreeNode 12 85 11 [1,7,0,6,10,0,9,4,0,3,2] [] [] t106939 = true := by
  dsimp only [t106939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146779_ok,t146780_ok,t146781_ok,t146782_ok]
  decide +kernel
def t106938 : CertTree := (.branch false t146775 [(4,t146776),(5,t146777),(8,t146778)])
theorem t106938_ok : checkTreeNode 12 85 11 [1,7,10,6,0,0,9,4,0,3,2] [] [] t106938 = true := by
  dsimp only [t106938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146775_ok,t146776_ok,t146777_ok,t146778_ok]
  decide +kernel
def t106937 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106937_ok : checkTreeNode 12 85 11 [1,7,0,6,0,0,9,4,0,3,2] [10] [] t106937 = true := by
  decide +kernel
def t106936 : CertTree := (.dual 10001 [(769,p 0x1320e61a314824318818c2),(1539,p 0x111ce61a294824318818c2),(769,p 0x41ce34529018c6)] [])
theorem t106936_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,0,4,10,3,2] [] [] t106936 = true := by
  decide +kernel
def t106935 : CertTree := (.branch false t146771 [(2,t146772),(4,t146773),(8,t146774)])
theorem t106935_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,10,4,0,3,2] [] [] t106935 = true := by
  dsimp only [t106935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146771_ok,t146772_ok,t146773_ok,t146774_ok]
  decide +kernel
def t106934 : CertTree := (.branch false t146767 [(2,t146768),(6,t146769),(8,t146770)])
theorem t106934_ok : checkTreeNode 12 85 11 [1,7,0,6,10,9,0,4,0,3,2] [] [] t106934 = true := by
  dsimp only [t106934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146767_ok,t146768_ok,t146769_ok,t146770_ok]
  decide +kernel
def t106933 : CertTree := (.branch false t146763 [(4,t146764),(6,t146765),(8,t146766)])
theorem t106933_ok : checkTreeNode 12 85 11 [1,7,10,6,0,9,0,4,0,3,2] [] [] t106933 = true := by
  dsimp only [t106933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146763_ok,t146764_ok,t146765_ok,t146766_ok]
  decide +kernel
def t106932 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106932_ok : checkTreeNode 12 85 11 [1,7,0,6,0,9,0,4,0,3,2] [10] [] t106932 = true := by
  decide +kernel
def t106931 : CertTree := (.conflictDup 3 5 8 11)
theorem t106931_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,0,4,10,3,2] [] [] t106931 = true := by
  decide +kernel
def t106930 : CertTree := (.branch false t146759 [(2,t146760),(5,t146761),(8,t146762)])
theorem t106930_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,10,4,0,3,2] [] [] t106930 = true := by
  dsimp only [t106930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146759_ok,t146760_ok,t146761_ok,t146762_ok]
  decide +kernel
def t106929 : CertTree := (.branch false t146755 [(2,t146756),(6,t146757),(8,t146758)])
theorem t106929_ok : checkTreeNode 12 85 11 [1,7,0,6,9,10,0,4,0,3,2] [] [] t106929 = true := by
  dsimp only [t106929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146755_ok,t146756_ok,t146757_ok,t146758_ok]
  decide +kernel
def t106928 : CertTree := (.branch false t146751 [(5,t146752),(6,t146753),(8,t146754)])
theorem t106928_ok : checkTreeNode 12 85 11 [1,7,10,6,9,0,0,4,0,3,2] [] [] t106928 = true := by
  dsimp only [t106928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146751_ok,t146752_ok,t146753_ok,t146754_ok]
  decide +kernel
def t106927 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106927_ok : checkTreeNode 12 85 11 [1,7,0,6,9,0,0,4,0,3,2] [10] [] t106927 = true := by
  decide +kernel
def t106926 : CertTree := (.conflictDup 2 4 8 11)
theorem t106926_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,0,4,10,3,2] [] [] t106926 = true := by
  decide +kernel
def t106925 : CertTree := (.branch false t146747 [(4,t146748),(5,t146749),(8,t146750)])
theorem t106925_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,10,4,0,3,2] [] [] t106925 = true := by
  dsimp only [t106925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146747_ok,t146748_ok,t146749_ok,t146750_ok]
  decide +kernel
def t106924 : CertTree := (.branch false t146743 [(4,t146744),(6,t146745),(8,t146746)])
theorem t106924_ok : checkTreeNode 12 85 11 [1,7,9,6,0,10,0,4,0,3,2] [] [] t106924 = true := by
  dsimp only [t106924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146743_ok,t146744_ok,t146745_ok,t146746_ok]
  decide +kernel
def t106923 : CertTree := (.conflictDup 1 3 3 5)
theorem t106923_ok : checkTreeNode 12 85 11 [1,7,9,6,10,0,0,4,0,3,2] [] [] t106923 = true := by
  decide +kernel
def t106922 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t106922_ok : checkTreeNode 12 85 11 [1,7,9,6,0,0,0,4,0,3,2] [10] [] t106922 = true := by
  decide +kernel
def t106921 : CertTree := (.conflictDup 5 7 8 11)
theorem t106921_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,7,4,10,3,2] [] [] t106921 = true := by
  decide +kernel
def t106920 : CertTree := (.conflictDup 3 5 5 8)
theorem t106920_ok : checkTreeNode 12 85 11 [1,0,6,10,9,8,7,4,0,3,2] [] [] t106920 = true := by
  decide +kernel
def t106919 : CertTree := (.conflictDup 0 2 6 8)
theorem t106919_ok : checkTreeNode 12 85 11 [1,10,6,0,9,8,7,4,0,3,2] [] [] t106919 = true := by
  decide +kernel
def t106918 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106918_ok : checkTreeNode 12 85 11 [1,0,6,0,9,8,7,4,0,3,2] [10] [] t106918 = true := by
  decide +kernel
def t106917 : CertTree := (.conflictDup 4 6 7 10)
theorem t106917_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,7,4,10,3,2] [] [] t106917 = true := by
  decide +kernel
def t106916 : CertTree := (.conflictDup 2 4 5 7)
theorem t106916_ok : checkTreeNode 12 85 11 [1,0,6,10,8,9,7,4,0,3,2] [] [] t106916 = true := by
  decide +kernel
def t106915 : CertTree := (.conflictDup 0 2 6 8)
theorem t106915_ok : checkTreeNode 12 85 11 [1,10,6,0,8,9,7,4,0,3,2] [] [] t106915 = true := by
  decide +kernel
def t106914 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106914_ok : checkTreeNode 12 85 11 [1,0,6,0,8,9,7,4,0,3,2] [10] [] t106914 = true := by
  decide +kernel
def t106913 : CertTree := (.conflictDup 2 4 8 11)
theorem t106913_ok : checkTreeNode 12 85 11 [1,0,6,9,8,0,7,4,10,3,2] [] [] t106913 = true := by
  decide +kernel
def t106912 : CertTree := (.conflictDup 3 5 5 7)
theorem t106912_ok : checkTreeNode 12 85 11 [1,0,6,9,8,10,7,4,0,3,2] [] [] t106912 = true := by
  decide +kernel
def t106911 : CertTree := (.conflictDup 0 2 6 8)
theorem t106911_ok : checkTreeNode 12 85 11 [1,10,6,9,8,0,7,4,0,3,2] [] [] t106911 = true := by
  decide +kernel
def t106910 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106910_ok : checkTreeNode 12 85 11 [1,0,6,9,8,0,7,4,0,3,2] [10] [] t106910 = true := by
  decide +kernel
def t106909 : CertTree := (.advance 6 8 t146742)
theorem t106909_ok : checkTreeNode 12 85 11 [1,9,6,0,8,0,7,4,0,3,2] [] [] t106909 = true := by
  dsimp only [t106909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146742_ok]
  decide +kernel
def t106908 : CertTree := (.conflictDup 2 4 7 9)
theorem t106908_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,7,4,10,3,2] [] [] t106908 = true := by
  decide +kernel
def t106907 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e2526162882),(1,p 0xa1082)] [])
theorem t106907_ok : checkTreeNode 12 85 11 [1,0,6,8,10,9,7,4,0,3,2] [] [] t106907 = true := by
  decide +kernel
def t106906 : CertTree := (.conflictDup 0 2 6 8)
theorem t106906_ok : checkTreeNode 12 85 11 [1,10,6,8,0,9,7,4,0,3,2] [] [] t106906 = true := by
  decide +kernel
def t106905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106905_ok : checkTreeNode 12 85 11 [1,0,6,8,0,9,7,4,0,3,2] [10] [] t106905 = true := by
  decide +kernel
def t106904 : CertTree := (.conflictDup 3 5 7 10)
theorem t106904_ok : checkTreeNode 12 85 11 [1,0,6,8,9,0,7,4,10,3,2] [] [] t106904 = true := by
  decide +kernel
def t106903 : CertTree := (.conflictDup 3 5 5 7)
theorem t106903_ok : checkTreeNode 12 85 11 [1,0,6,8,9,10,7,4,0,3,2] [] [] t106903 = true := by
  decide +kernel
def t106902 : CertTree := (.conflictDup 0 2 6 8)
theorem t106902_ok : checkTreeNode 12 85 11 [1,10,6,8,9,0,7,4,0,3,2] [] [] t106902 = true := by
  decide +kernel
def t106901 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106901_ok : checkTreeNode 12 85 11 [1,0,6,8,9,0,7,4,0,3,2] [10] [] t106901 = true := by
  decide +kernel
def t106900 : CertTree := (.advance 6 8 t146741)
theorem t106900_ok : checkTreeNode 12 85 11 [1,9,6,8,0,0,7,4,0,3,2] [] [] t106900 = true := by
  dsimp only [t106900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146741_ok]
  decide +kernel
def t106899 : CertTree := (.conflictDup 0 3 8 11)
theorem t106899_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,7,4,10,3,2] [] [] t106899 = true := by
  decide +kernel
def t106898 : CertTree := (.advance 6 8 t146740)
theorem t106898_ok : checkTreeNode 12 85 11 [1,8,6,0,0,10,7,4,0,3,2] [] [] t106898 = true := by
  dsimp only [t106898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146740_ok]
  decide +kernel
def t106897 : CertTree := (.advance 6 8 t146739)
theorem t106897_ok : checkTreeNode 12 85 11 [1,8,6,0,10,0,7,4,0,3,2] [] [] t106897 = true := by
  dsimp only [t106897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146739_ok]
  decide +kernel
def t106896 : CertTree := (.advance 6 8 t146738)
theorem t106896_ok : checkTreeNode 12 85 11 [1,8,6,10,0,0,7,4,0,3,2] [] [] t106896 = true := by
  dsimp only [t106896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146738_ok]
  decide +kernel
def t106895 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t106895_ok : checkTreeNode 12 85 11 [1,8,6,0,0,0,7,4,0,3,2] [10] [] t106895 = true := by
  decide +kernel
def t106894 : CertTree := (.conflictDup 5 7 8 11)
theorem t106894_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,8,4,10,3,2] [] [] t106894 = true := by
  decide +kernel
def t106893 : CertTree := (.conflictDup 3 5 5 8)
theorem t106893_ok : checkTreeNode 12 85 11 [1,0,6,10,9,7,8,4,0,3,2] [] [] t106893 = true := by
  decide +kernel
def t106892 : CertTree := (.conflictDup 1 3 4 6)
theorem t106892_ok : checkTreeNode 12 85 11 [1,10,6,0,9,7,8,4,0,3,2] [] [] t106892 = true := by
  decide +kernel
def t106891 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106891_ok : checkTreeNode 12 85 11 [1,0,6,0,9,7,8,4,0,3,2] [10] [] t106891 = true := by
  decide +kernel
def t106890 : CertTree := (.conflictDup 4 6 8 11)
theorem t106890_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,9,4,10,3,2] [] [] t106890 = true := by
  decide +kernel
def t106889 : CertTree := (.conflictDup 2 4 5 7)
theorem t106889_ok : checkTreeNode 12 85 11 [1,0,6,10,8,7,9,4,0,3,2] [] [] t106889 = true := by
  decide +kernel
def t106888 : CertTree := (.conflictDup 1 3 5 7)
theorem t106888_ok : checkTreeNode 12 85 11 [1,10,6,0,8,7,9,4,0,3,2] [] [] t106888 = true := by
  decide +kernel
def t106887 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106887_ok : checkTreeNode 12 85 11 [1,0,6,0,8,7,9,4,0,3,2] [10] [] t106887 = true := by
  decide +kernel
def t106886 : CertTree := (.conflictDup 6 8 8 10)
theorem t106886_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,9,4,10,3,2] [] [] t106886 = true := by
  decide +kernel
def t106885 : CertTree := (.branch false t146735 [(1,t146736),(8,t146737)])
theorem t106885_ok : checkTreeNode 12 85 11 [1,0,6,8,10,7,9,4,0,3,2] [] [] t106885 = true := by
  dsimp only [t106885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146735_ok,t146736_ok,t146737_ok]
  decide +kernel
def t106884 : CertTree := (.conflictDup 1 3 5 7)
theorem t106884_ok : checkTreeNode 12 85 11 [1,10,6,8,0,7,9,4,0,3,2] [] [] t106884 = true := by
  decide +kernel
def t106883 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106883_ok : checkTreeNode 12 85 11 [1,0,6,8,0,7,9,4,0,3,2] [10] [] t106883 = true := by
  decide +kernel
def t106882 : CertTree := (.conflictDup 3 5 7 10)
theorem t106882_ok : checkTreeNode 12 85 11 [1,0,6,8,9,7,0,4,10,3,2] [] [] t106882 = true := by
  decide +kernel
def t106881 : CertTree := (.conflictDup 2 4 6 8)
theorem t106881_ok : checkTreeNode 12 85 11 [1,0,6,8,9,7,10,4,0,3,2] [] [] t106881 = true := by
  decide +kernel
def t106880 : CertTree := (.conflictDup 1 3 4 6)
theorem t106880_ok : checkTreeNode 12 85 11 [1,10,6,8,9,7,0,4,0,3,2] [] [] t106880 = true := by
  decide +kernel
def t106879 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106879_ok : checkTreeNode 12 85 11 [1,0,6,8,9,7,0,4,0,3,2] [10] [] t106879 = true := by
  decide +kernel
def t106878 : CertTree := (.branch false t146731 [(4,t146732),(6,t146733),(8,t146734)])
theorem t106878_ok : checkTreeNode 12 85 11 [1,9,6,8,0,7,0,4,0,3,2] [] [] t106878 = true := by
  dsimp only [t106878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146731_ok,t146732_ok,t146733_ok,t146734_ok]
  decide +kernel
def t106877 : CertTree := (.conflictDup 0 3 8 11)
theorem t106877_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,0,4,10,3,2] [] [] t106877 = true := by
  decide +kernel
def t106876 : CertTree := (.conflictDup 1 3 6 8)
theorem t106876_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,10,4,0,3,2] [] [] t106876 = true := by
  decide +kernel
def t106875 : CertTree := (.branch false t146727 [(3,t146728),(6,t146729),(8,t146730)])
theorem t106875_ok : checkTreeNode 12 85 11 [1,8,6,0,10,7,0,4,0,3,2] [] [] t106875 = true := by
  dsimp only [t106875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146727_ok,t146728_ok,t146729_ok,t146730_ok]
  decide +kernel
def t106874 : CertTree := (.branch false t146723 [(4,t146724),(6,t146725),(8,t146726)])
theorem t106874_ok : checkTreeNode 12 85 11 [1,8,6,10,0,7,0,4,0,3,2] [] [] t106874 = true := by
  dsimp only [t106874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146723_ok,t146724_ok,t146725_ok,t146726_ok]
  decide +kernel
def t106873 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106873_ok : checkTreeNode 12 85 11 [1,8,6,0,0,7,0,4,0,3,2] [10] [] t106873 = true := by
  decide +kernel
def t106872 : CertTree := (.conflictDup 5 7 7 10)
theorem t106872_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,8,4,10,3,2] [] [] t106872 = true := by
  decide +kernel
def t106871 : CertTree := (.conflictDup 3 5 5 7)
theorem t106871_ok : checkTreeNode 12 85 11 [1,0,6,10,7,9,8,4,0,3,2] [] [] t106871 = true := by
  decide +kernel
def t106870 : CertTree := (.conflictDup 0 3 5 7)
theorem t106870_ok : checkTreeNode 12 85 11 [1,10,6,0,7,9,8,4,0,3,2] [] [] t106870 = true := by
  decide +kernel
def t106869 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106869_ok : checkTreeNode 12 85 11 [1,0,6,0,7,9,8,4,0,3,2] [10] [] t106869 = true := by
  decide +kernel
def t106868 : CertTree := (.conflictDup 2 4 8 11)
theorem t106868_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,8,4,10,3,2] [] [] t106868 = true := by
  decide +kernel
def t106867 : CertTree := (.conflictDup 2 5 5 8)
theorem t106867_ok : checkTreeNode 12 85 11 [1,0,6,9,7,10,8,4,0,3,2] [] [] t106867 = true := by
  decide +kernel
def t106866 : CertTree := (.conflictDup 1 3 3 5)
theorem t106866_ok : checkTreeNode 12 85 11 [1,10,6,9,7,0,8,4,0,3,2] [] [] t106866 = true := by
  decide +kernel
def t106865 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106865_ok : checkTreeNode 12 85 11 [1,0,6,9,7,0,8,4,0,3,2] [10] [] t106865 = true := by
  decide +kernel
def t106864 : CertTree := (.branch false t146719 [(3,t146720),(5,t146721),(8,t146722)])
theorem t106864_ok : checkTreeNode 12 85 11 [1,9,6,0,7,0,8,4,0,3,2] [] [] t106864 = true := by
  dsimp only [t106864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146719_ok,t146720_ok,t146721_ok,t146722_ok]
  decide +kernel
def t106863 : CertTree := (.conflictDup 4 6 8 11)
theorem t106863_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,9,4,10,3,2] [] [] t106863 = true := by
  decide +kernel
def t106862 : CertTree := (.conflictDup 3 5 5 7)
theorem t106862_ok : checkTreeNode 12 85 11 [1,0,6,10,7,8,9,4,0,3,2] [] [] t106862 = true := by
  decide +kernel
def t106861 : CertTree := (.conflictDup 0 3 5 7)
theorem t106861_ok : checkTreeNode 12 85 11 [1,10,6,0,7,8,9,4,0,3,2] [] [] t106861 = true := by
  decide +kernel
def t106860 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106860_ok : checkTreeNode 12 85 11 [1,0,6,0,7,8,9,4,0,3,2] [10] [] t106860 = true := by
  decide +kernel
def t106859 : CertTree := (.conflictDup 3 5 8 11)
theorem t106859_ok : checkTreeNode 12 85 11 [1,0,6,8,7,0,9,4,10,3,2] [] [] t106859 = true := by
  decide +kernel
def t106858 : CertTree := (.dual 10001 [(556,p 0x5cb4a05a4e29261a3082),(555,p 0x2e5a502527162882)] [])
theorem t106858_ok : checkTreeNode 12 85 11 [1,0,6,8,7,10,9,4,0,3,2] [] [] t106858 = true := by
  decide +kernel
def t106857 : CertTree := (.advance 0 2 t146718)
theorem t106857_ok : checkTreeNode 12 85 11 [1,10,6,8,7,0,9,4,0,3,2] [] [] t106857 = true := by
  dsimp only [t106857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146718_ok]
  decide +kernel
def t106856 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398818c3162882),(1,p 0x2e5a50252722398a18c4122082),(2,p 0x172d2822398a18c4122082),(3,p 0x16948f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t106856_ok : checkTreeNode 12 85 11 [1,0,6,8,7,0,9,4,0,3,2] [10] [] t106856 = true := by
  decide +kernel
def t106855 : CertTree := (.conflictDup 3 5 8 11)
theorem t106855_ok : checkTreeNode 12 85 11 [1,0,6,8,7,9,0,4,10,3,2] [] [] t106855 = true := by
  decide +kernel
def t106854 : CertTree := (.conflictDup 2 4 6 8)
theorem t106854_ok : checkTreeNode 12 85 11 [1,0,6,8,7,9,10,4,0,3,2] [] [] t106854 = true := by
  decide +kernel
def t106853 : CertTree := (.conflictDup 1 3 4 6)
theorem t106853_ok : checkTreeNode 12 85 11 [1,10,6,8,7,9,0,4,0,3,2] [] [] t106853 = true := by
  decide +kernel
def t106852 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t106852_ok : checkTreeNode 12 85 11 [1,0,6,8,7,9,0,4,0,3,2] [10] [] t106852 = true := by
  decide +kernel
def t106851 : CertTree := (.conflictDup 0 3 8 11)
theorem t106851_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,0,4,10,3,2] [] [] t106851 = true := by
  decide +kernel
def t106850 : CertTree := (.conflictDup 1 3 6 8)
theorem t106850_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,10,4,0,3,2] [] [] t106850 = true := by
  decide +kernel
def t106849 : CertTree := (.branch false t146714 [(3,t146715),(6,t146716),(8,t146717)])
theorem t106849_ok : checkTreeNode 12 85 11 [1,8,6,0,7,10,0,4,0,3,2] [] [] t106849 = true := by
  dsimp only [t106849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146714_ok,t146715_ok,t146716_ok,t146717_ok]
  decide +kernel
def t106848 : CertTree := (.branch false t146710 [(5,t146711),(6,t146712),(8,t146713)])
theorem t106848_ok : checkTreeNode 12 85 11 [1,8,6,10,7,0,0,4,0,3,2] [] [] t106848 = true := by
  dsimp only [t106848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146710_ok,t146711_ok,t146712_ok,t146713_ok]
  decide +kernel
def t106847 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t106847_ok : checkTreeNode 12 85 11 [1,8,6,0,7,0,0,4,0,3,2] [10] [] t106847 = true := by
  decide +kernel
def t68832 : CertTree := (.dual 9999 [(526,p 0x2e89a31482c418820c2),(1053,p 0x2269a294824318818c2),(2105,p 0x44d2c529018c6)] [])
theorem t68832_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,0,4,9,3,2] [] [] t68832 = true := by
  decide +kernel
def t68831 : CertTree := (.branch false t106937 [(2,t106938),(4,t106939),(5,t106940),(8,t106941)])
theorem t68831_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,9,4,0,3,2] [] [] t68831 = true := by
  dsimp only [t68831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106937_ok,t106938_ok,t106939_ok,t106940_ok,t106941_ok]
  decide +kernel
def t68830 : CertTree := (.branch false t106932 [(2,t106933),(4,t106934),(6,t106935),(8,t106936)])
theorem t68830_ok : checkTreeNode 12 85 10 [1,7,0,6,0,9,0,4,0,3,2] [] [] t68830 = true := by
  dsimp only [t68830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106932_ok,t106933_ok,t106934_ok,t106935_ok,t106936_ok]
  decide +kernel
def t68829 : CertTree := (.branch false t106927 [(2,t106928),(5,t106929),(6,t106930),(8,t106931)])
theorem t68829_ok : checkTreeNode 12 85 10 [1,7,0,6,9,0,0,4,0,3,2] [] [] t68829 = true := by
  dsimp only [t68829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106927_ok,t106928_ok,t106929_ok,t106930_ok,t106931_ok]
  decide +kernel
def t68828 : CertTree := (.branch false t106922 [(4,t106923),(5,t106924),(6,t106925),(8,t106926)])
theorem t68828_ok : checkTreeNode 12 85 10 [1,7,9,6,0,0,0,4,0,3,2] [] [] t68828 = true := by
  dsimp only [t68828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106922_ok,t106923_ok,t106924_ok,t106925_ok,t106926_ok]
  decide +kernel
def t68827 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t68827_ok : checkTreeNode 12 85 10 [1,7,0,6,0,0,0,4,0,3,2] [9] [] t68827 = true := by
  decide +kernel
def t68826 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t68826_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,7,4,9,3,2] [] [] t68826 = true := by
  decide +kernel
def t68825 : CertTree := (.branch false t106918 [(1,t106919),(3,t106920),(8,t106921)])
theorem t68825_ok : checkTreeNode 12 85 10 [1,0,6,0,9,8,7,4,0,3,2] [] [] t68825 = true := by
  dsimp only [t68825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106918_ok,t106919_ok,t106920_ok,t106921_ok]
  decide +kernel
def t68824 : CertTree := (.conflictDup 2 4 5 7)
theorem t68824_ok : checkTreeNode 12 85 10 [1,0,6,9,0,8,7,4,0,3,2] [] [] t68824 = true := by
  decide +kernel
def t68823 : CertTree := (.conflictDup 1 3 5 7)
theorem t68823_ok : checkTreeNode 12 85 10 [1,9,6,0,0,8,7,4,0,3,2] [] [] t68823 = true := by
  decide +kernel
def t68822 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68822_ok : checkTreeNode 12 85 10 [1,0,6,0,0,8,7,4,0,3,2] [9] [] t68822 = true := by
  decide +kernel
def t68821 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68821_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,7,4,9,3,2] [] [] t68821 = true := by
  decide +kernel
def t68820 : CertTree := (.branch false t106914 [(1,t106915),(3,t106916),(8,t106917)])
theorem t68820_ok : checkTreeNode 12 85 10 [1,0,6,0,8,9,7,4,0,3,2] [] [] t68820 = true := by
  dsimp only [t68820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106914_ok,t106915_ok,t106916_ok,t106917_ok]
  decide +kernel
def t68819 : CertTree := (.branch false t106910 [(1,t106911),(5,t106912),(8,t106913)])
theorem t68819_ok : checkTreeNode 12 85 10 [1,0,6,9,8,0,7,4,0,3,2] [] [] t68819 = true := by
  dsimp only [t68819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106910_ok,t106911_ok,t106912_ok,t106913_ok]
  decide +kernel
def t68818 : CertTree := (.advance 0 2 t106909)
theorem t68818_ok : checkTreeNode 12 85 10 [1,9,6,0,8,0,7,4,0,3,2] [] [] t68818 = true := by
  dsimp only [t68818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106909_ok]
  decide +kernel
def t68817 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68817_ok : checkTreeNode 12 85 10 [1,0,6,0,8,0,7,4,0,3,2] [9] [] t68817 = true := by
  decide +kernel
def t68816 : CertTree := (.conflictDup 2 4 8 11)
theorem t68816_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,7,4,9,3,2] [] [] t68816 = true := by
  decide +kernel
def t68815 : CertTree := (.branch false t106905 [(1,t106906),(4,t106907),(8,t106908)])
theorem t68815_ok : checkTreeNode 12 85 10 [1,0,6,8,0,9,7,4,0,3,2] [] [] t68815 = true := by
  dsimp only [t68815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106905_ok,t106906_ok,t106907_ok,t106908_ok]
  decide +kernel
def t68814 : CertTree := (.branch false t106901 [(1,t106902),(5,t106903),(8,t106904)])
theorem t68814_ok : checkTreeNode 12 85 10 [1,0,6,8,9,0,7,4,0,3,2] [] [] t68814 = true := by
  dsimp only [t68814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106901_ok,t106902_ok,t106903_ok,t106904_ok]
  decide +kernel
def t68813 : CertTree := (.advance 0 2 t106900)
theorem t68813_ok : checkTreeNode 12 85 10 [1,9,6,8,0,0,7,4,0,3,2] [] [] t68813 = true := by
  dsimp only [t68813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106900_ok]
  decide +kernel
def t68812 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t68812_ok : checkTreeNode 12 85 10 [1,0,6,8,0,0,7,4,0,3,2] [9] [] t68812 = true := by
  decide +kernel
def t68811 : CertTree := (.branch false t106895 [(3,t106896),(4,t106897),(5,t106898),(8,t106899)])
theorem t68811_ok : checkTreeNode 12 85 10 [1,8,6,0,0,0,7,4,0,3,2] [] [] t68811 = true := by
  dsimp only [t68811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106895_ok,t106896_ok,t106897_ok,t106898_ok,t106899_ok]
  decide +kernel
def t68810 : CertTree := (.conflictDup 6 8 8 10)
theorem t68810_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,8,4,9,3,2] [] [] t68810 = true := by
  decide +kernel
def t68809 : CertTree := (.branch false t106891 [(1,t106892),(3,t106893),(8,t106894)])
theorem t68809_ok : checkTreeNode 12 85 10 [1,0,6,0,9,7,8,4,0,3,2] [] [] t68809 = true := by
  dsimp only [t68809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106891_ok,t106892_ok,t106893_ok,t106894_ok]
  decide +kernel
def t68808 : CertTree := (.conflictDup 2 4 5 7)
theorem t68808_ok : checkTreeNode 12 85 10 [1,0,6,9,0,7,8,4,0,3,2] [] [] t68808 = true := by
  decide +kernel
def t68807 : CertTree := (.conflictDup 1 3 5 7)
theorem t68807_ok : checkTreeNode 12 85 10 [1,9,6,0,0,7,8,4,0,3,2] [] [] t68807 = true := by
  decide +kernel
def t68806 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68806_ok : checkTreeNode 12 85 10 [1,0,6,0,0,7,8,4,0,3,2] [9] [] t68806 = true := by
  decide +kernel
def t68805 : CertTree := (.dual 16 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728b14830e1882),(1,p 0x88e730b14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t68805_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,0,4,9,3,2] [] [] t68805 = true := by
  decide +kernel
def t68804 : CertTree := (.branch false t106887 [(1,t106888),(3,t106889),(8,t106890)])
theorem t68804_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,9,4,0,3,2] [] [] t68804 = true := by
  dsimp only [t68804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106887_ok,t106888_ok,t106889_ok,t106890_ok]
  decide +kernel
def t68803 : CertTree := (.conflictDup 2 4 4 6)
theorem t68803_ok : checkTreeNode 12 85 10 [1,0,6,9,8,7,0,4,0,3,2] [] [] t68803 = true := by
  decide +kernel
def t68802 : CertTree := (.conflictDup 1 3 4 6)
theorem t68802_ok : checkTreeNode 12 85 10 [1,9,6,0,8,7,0,4,0,3,2] [] [] t68802 = true := by
  decide +kernel
def t68801 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68801_ok : checkTreeNode 12 85 10 [1,0,6,0,8,7,0,4,0,3,2] [9] [] t68801 = true := by
  decide +kernel
def t68800 : CertTree := (.conflictDup 2 4 8 11)
theorem t68800_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,0,4,9,3,2] [] [] t68800 = true := by
  decide +kernel
def t68799 : CertTree := (.branch false t106883 [(1,t106884),(4,t106885),(8,t106886)])
theorem t68799_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,9,4,0,3,2] [] [] t68799 = true := by
  dsimp only [t68799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106883_ok,t106884_ok,t106885_ok,t106886_ok]
  decide +kernel
def t68798 : CertTree := (.branch false t106879 [(1,t106880),(6,t106881),(8,t106882)])
theorem t68798_ok : checkTreeNode 12 85 10 [1,0,6,8,9,7,0,4,0,3,2] [] [] t68798 = true := by
  dsimp only [t68798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106879_ok,t106880_ok,t106881_ok,t106882_ok]
  decide +kernel
def t68797 : CertTree := (.advance 0 2 t106878)
theorem t68797_ok : checkTreeNode 12 85 10 [1,9,6,8,0,7,0,4,0,3,2] [] [] t68797 = true := by
  dsimp only [t68797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106878_ok]
  decide +kernel
def t68796 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68796_ok : checkTreeNode 12 85 10 [1,0,6,8,0,7,0,4,0,3,2] [9] [] t68796 = true := by
  decide +kernel
def t68795 : CertTree := (.branch false t106873 [(3,t106874),(4,t106875),(6,t106876),(8,t106877)])
theorem t68795_ok : checkTreeNode 12 85 10 [1,8,6,0,0,7,0,4,0,3,2] [] [] t68795 = true := by
  dsimp only [t68795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106873_ok,t106874_ok,t106875_ok,t106876_ok,t106877_ok]
  decide +kernel
def t68794 : CertTree := (.conflictDup 6 8 8 10)
theorem t68794_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,8,4,9,3,2] [] [] t68794 = true := by
  decide +kernel
def t68793 : CertTree := (.branch false t106869 [(1,t106870),(3,t106871),(8,t106872)])
theorem t68793_ok : checkTreeNode 12 85 10 [1,0,6,0,7,9,8,4,0,3,2] [] [] t68793 = true := by
  dsimp only [t68793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106869_ok,t106870_ok,t106871_ok,t106872_ok]
  decide +kernel
def t68792 : CertTree := (.branch false t106865 [(1,t106866),(5,t106867),(8,t106868)])
theorem t68792_ok : checkTreeNode 12 85 10 [1,0,6,9,7,0,8,4,0,3,2] [] [] t68792 = true := by
  dsimp only [t68792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106865_ok,t106866_ok,t106867_ok,t106868_ok]
  decide +kernel
def t68791 : CertTree := (.advance 0 2 t106864)
theorem t68791_ok : checkTreeNode 12 85 10 [1,9,6,0,7,0,8,4,0,3,2] [] [] t68791 = true := by
  dsimp only [t68791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106864_ok]
  decide +kernel
def t68790 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t68790_ok : checkTreeNode 12 85 10 [1,0,6,0,7,0,8,4,0,3,2] [9] [] t68790 = true := by
  decide +kernel
def t68789 : CertTree := (.dual 16 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728b14830e1882),(1,p 0x88e730b14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t68789_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,0,4,9,3,2] [] [] t68789 = true := by
  decide +kernel
def t68788 : CertTree := (.branch false t106860 [(1,t106861),(3,t106862),(8,t106863)])
theorem t68788_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,9,4,0,3,2] [] [] t68788 = true := by
  dsimp only [t68788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106860_ok,t106861_ok,t106862_ok,t106863_ok]
  decide +kernel
def t68787 : CertTree := (.conflictDup 2 4 4 6)
theorem t68787_ok : checkTreeNode 12 85 10 [1,0,6,9,7,8,0,4,0,3,2] [] [] t68787 = true := by
  decide +kernel
def t68786 : CertTree := (.conflictDup 1 3 4 6)
theorem t68786_ok : checkTreeNode 12 85 10 [1,9,6,0,7,8,0,4,0,3,2] [] [] t68786 = true := by
  decide +kernel
def t68785 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68785_ok : checkTreeNode 12 85 10 [1,0,6,0,7,8,0,4,0,3,2] [9] [] t68785 = true := by
  decide +kernel
def t68784 : CertTree := (.conflictDup 2 4 8 11)
theorem t68784_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,0,4,9,3,2] [] [] t68784 = true := by
  decide +kernel
def t68783 : CertTree := (.branch false t106856 [(1,t106857),(5,t106858),(8,t106859)])
theorem t68783_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,9,4,0,3,2] [] [] t68783 = true := by
  dsimp only [t68783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106856_ok,t106857_ok,t106858_ok,t106859_ok]
  decide +kernel
def t68782 : CertTree := (.branch false t106852 [(1,t106853),(6,t106854),(8,t106855)])
theorem t68782_ok : checkTreeNode 12 85 10 [1,0,6,8,7,9,0,4,0,3,2] [] [] t68782 = true := by
  dsimp only [t68782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106852_ok,t106853_ok,t106854_ok,t106855_ok]
  decide +kernel
def t68781 : CertTree := (.conflictDup 1 3 3 5)
theorem t68781_ok : checkTreeNode 12 85 10 [1,9,6,8,7,0,0,4,0,3,2] [] [] t68781 = true := by
  decide +kernel
def t68780 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t68780_ok : checkTreeNode 12 85 10 [1,0,6,8,7,0,0,4,0,3,2] [9] [] t68780 = true := by
  decide +kernel
def t68779 : CertTree := (.branch false t106847 [(3,t106848),(5,t106849),(6,t106850),(8,t106851)])
theorem t68779_ok : checkTreeNode 12 85 10 [1,8,6,0,7,0,0,4,0,3,2] [] [] t68779 = true := by
  dsimp only [t68779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106847_ok,t106848_ok,t106849_ok,t106850_ok,t106851_ok]
  decide +kernel
def t36882 : CertTree := (.branch false t68827 [(2,t68828),(4,t68829),(5,t68830),(6,t68831),(8,t68832)])
theorem t36882_ok : checkTreeNode 12 85 9 [1,7,0,6,0,0,0,4,0,3,2] [] [] t36882 = true := by
  dsimp only [t36882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68827_ok,t68828_ok,t68829_ok,t68830_ok,t68831_ok,t68832_ok]
  decide +kernel
def t36881 : CertTree := (.conflictDup 6 8 8 10)
theorem t36881_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,7,4,8,3,2] [] [] t36881 = true := by
  decide +kernel
def t36880 : CertTree := (.branch false t68822 [(1,t68823),(3,t68824),(4,t68825),(8,t68826)])
theorem t36880_ok : checkTreeNode 12 85 9 [1,0,6,0,0,8,7,4,0,3,2] [] [] t36880 = true := by
  dsimp only [t36880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68822_ok,t68823_ok,t68824_ok,t68825_ok,t68826_ok]
  decide +kernel
def t36879 : CertTree := (.branch false t68817 [(1,t68818),(3,t68819),(5,t68820),(8,t68821)])
theorem t36879_ok : checkTreeNode 12 85 9 [1,0,6,0,8,0,7,4,0,3,2] [] [] t36879 = true := by
  dsimp only [t36879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68817_ok,t68818_ok,t68819_ok,t68820_ok,t68821_ok]
  decide +kernel
def t36878 : CertTree := (.branch false t68812 [(1,t68813),(4,t68814),(5,t68815),(8,t68816)])
theorem t36878_ok : checkTreeNode 12 85 9 [1,0,6,8,0,0,7,4,0,3,2] [] [] t36878 = true := by
  dsimp only [t36878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68812_ok,t68813_ok,t68814_ok,t68815_ok,t68816_ok]
  decide +kernel
def t36877 : CertTree := (.advance 0 2 t68811)
theorem t36877_ok : checkTreeNode 12 85 9 [1,8,6,0,0,0,7,4,0,3,2] [] [] t36877 = true := by
  dsimp only [t36877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68811_ok]
  decide +kernel
def t36876 : CertTree := (.dual 48 [(2,p 0x172d2816939344f1883162882),(1,p 0x172d281293913cd1483122082),(2,p 0xb9694113cd1083122082),(3,p 0x5a523cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t36876_ok : checkTreeNode 12 85 9 [1,0,6,0,0,0,7,4,0,3,2] [8] [] t36876 = true := by
  decide +kernel
def t36875 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36875_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,0,4,8,3,2] [] [] t36875 = true := by
  decide +kernel
def t36874 : CertTree := (.branch false t68806 [(1,t68807),(3,t68808),(4,t68809),(8,t68810)])
theorem t36874_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,8,4,0,3,2] [] [] t36874 = true := by
  dsimp only [t36874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68806_ok,t68807_ok,t68808_ok,t68809_ok,t68810_ok]
  decide +kernel
def t36873 : CertTree := (.branch false t68801 [(1,t68802),(3,t68803),(6,t68804),(8,t68805)])
theorem t36873_ok : checkTreeNode 12 85 9 [1,0,6,0,8,7,0,4,0,3,2] [] [] t36873 = true := by
  dsimp only [t36873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68801_ok,t68802_ok,t68803_ok,t68804_ok,t68805_ok]
  decide +kernel
def t36872 : CertTree := (.branch false t68796 [(1,t68797),(4,t68798),(6,t68799),(8,t68800)])
theorem t36872_ok : checkTreeNode 12 85 9 [1,0,6,8,0,7,0,4,0,3,2] [] [] t36872 = true := by
  dsimp only [t36872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68796_ok,t68797_ok,t68798_ok,t68799_ok,t68800_ok]
  decide +kernel
def t36871 : CertTree := (.advance 0 2 t68795)
theorem t36871_ok : checkTreeNode 12 85 9 [1,8,6,0,0,7,0,4,0,3,2] [] [] t36871 = true := by
  dsimp only [t36871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68795_ok]
  decide +kernel
def t36870 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t36870_ok : checkTreeNode 12 85 9 [1,0,6,0,0,7,0,4,0,3,2] [8] [] t36870 = true := by
  decide +kernel
def t36869 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36869_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,0,4,8,3,2] [] [] t36869 = true := by
  decide +kernel
def t36868 : CertTree := (.branch false t68790 [(1,t68791),(3,t68792),(5,t68793),(8,t68794)])
theorem t36868_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,8,4,0,3,2] [] [] t36868 = true := by
  dsimp only [t36868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68790_ok,t68791_ok,t68792_ok,t68793_ok,t68794_ok]
  decide +kernel
def t36867 : CertTree := (.branch false t68785 [(1,t68786),(3,t68787),(6,t68788),(8,t68789)])
theorem t36867_ok : checkTreeNode 12 85 9 [1,0,6,0,7,8,0,4,0,3,2] [] [] t36867 = true := by
  dsimp only [t36867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68785_ok,t68786_ok,t68787_ok,t68788_ok,t68789_ok]
  decide +kernel
def t36866 : CertTree := (.branch false t68780 [(1,t68781),(5,t68782),(6,t68783),(8,t68784)])
theorem t36866_ok : checkTreeNode 12 85 9 [1,0,6,8,7,0,0,4,0,3,2] [] [] t36866 = true := by
  dsimp only [t36866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68780_ok,t68781_ok,t68782_ok,t68783_ok,t68784_ok]
  decide +kernel
def t36865 : CertTree := (.advance 0 2 t68779)
theorem t36865_ok : checkTreeNode 12 85 9 [1,8,6,0,7,0,0,4,0,3,2] [] [] t36865 = true := by
  dsimp only [t36865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68779_ok]
  decide +kernel
def t36864 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36864_ok : checkTreeNode 12 85 9 [1,0,6,0,7,0,0,4,0,3,2] [8] [] t36864 = true := by
  decide +kernel
def t18589 : CertTree := (.advance 0 2 t36882)
theorem t18589_ok : checkTreeNode 12 85 8 [1,7,0,6,0,0,0,4,0,3,2] [] [] t18589 = true := by
  dsimp only [t18589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36882_ok]
  decide +kernel
def t18588 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t18588_ok : checkTreeNode 12 85 8 [1,0,0,6,0,0,0,4,0,3,2] [7] [] t18588 = true := by
  decide +kernel
def t18587 : CertTree := (.dual 10000 [(111,p 0x5d744d1883122082),(1111,p 0x4d13cd1483122082),(667,p 0x113cd14840e1882),(111,p 0x1a294a)] [])
theorem t18587_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,0,4,7,3,2] [] [] t18587 = true := by
  decide +kernel
def t18586 : CertTree := (.branch false t36876 [(1,t36877),(3,t36878),(4,t36879),(5,t36880),(8,t36881)])
theorem t18586_ok : checkTreeNode 12 85 8 [1,0,6,0,0,0,7,4,0,3,2] [] [] t18586 = true := by
  dsimp only [t18586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36876_ok,t36877_ok,t36878_ok,t36879_ok,t36880_ok,t36881_ok]
  decide +kernel
def t18585 : CertTree := (.branch false t36870 [(1,t36871),(3,t36872),(4,t36873),(6,t36874),(8,t36875)])
theorem t18585_ok : checkTreeNode 12 85 8 [1,0,6,0,0,7,0,4,0,3,2] [] [] t18585 = true := by
  dsimp only [t18585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36870_ok,t36871_ok,t36872_ok,t36873_ok,t36874_ok,t36875_ok]
  decide +kernel
def t18584 : CertTree := (.branch false t36864 [(1,t36865),(3,t36866),(5,t36867),(6,t36868),(8,t36869)])
theorem t18584_ok : checkTreeNode 12 85 8 [1,0,6,0,7,0,0,4,0,3,2] [] [] t18584 = true := by
  dsimp only [t18584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36864_ok,t36865_ok,t36866_ok,t36867_ok,t36868_ok,t36869_ok]
  decide +kernel
end Pure12L85
