import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230167 : CertTree := (.conflictDup 1 5 6 10)
theorem t230167_ok : checkTreeNode 11 72 18 [4,1,17,10,2,6,7,9,11,3] [] [] t230167 = true := by
  decide +kernel
def t230166 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230166_ok : checkTreeNode 11 72 18 [4,1,0,10,2,6,7,9,11,3] [17] [] t230166 = true := by
  decide +kernel
def t229451 : CertTree := (.branch false t230166 [(2,t230167)])
theorem t229451_ok : checkTreeNode 11 72 17 [4,1,0,10,2,6,7,9,11,3] [] [] t229451 = true := by
  dsimp only [t229451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230166_ok,t230167_ok]
  decide +kernel
def t227587 : CertTree := (.advance 6 8 t229451)
theorem t227587_ok : checkTreeNode 11 72 16 [4,1,0,10,2,6,7,9,11,3] [] [] t227587 = true := by
  dsimp only [t227587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229451_ok]
  decide +kernel
def t224127 : CertTree := (.conflictDup 3 7 7 10)
theorem t224127_ok : checkTreeNode 11 72 15 [4,1,0,10,2,7,6,14,8,3] [] [] t224127 = true := by
  decide +kernel
def t224126 : CertTree := (.conflictDup 1 3 4 7)
theorem t224126_ok : checkTreeNode 11 72 15 [4,1,14,10,2,7,6,0,8,3] [] [] t224126 = true := by
  decide +kernel
def t224125 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224125_ok : checkTreeNode 11 72 15 [4,1,0,10,2,7,6,0,8,3] [14] [] t224125 = true := by
  decide +kernel
def t224124 : CertTree := (.conflictDup 0 5 6 10)
theorem t224124_ok : checkTreeNode 11 72 15 [4,1,11,14,2,6,9,13,7,3] [] [] t224124 = true := by
  decide +kernel
def t224123 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t224123_ok : checkTreeNode 11 72 15 [4,1,11,0,2,6,9,13,7,3] [14] [] t224123 = true := by
  decide +kernel
def t224122 : CertTree := (.advance 4 7 t227587)
theorem t224122_ok : checkTreeNode 11 72 15 [4,1,0,10,2,6,7,9,11,3] [] [] t224122 = true := by
  dsimp only [t224122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227587_ok]
  decide +kernel
def t224121 : CertTree := (.conflictDup 0 4 7 10)
theorem t224121_ok : checkTreeNode 11 72 15 [4,1,14,6,2,9,7,12,10,3] [] [] t224121 = true := by
  decide +kernel
def t224120 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224120_ok : checkTreeNode 11 72 15 [4,1,0,6,2,9,7,12,10,3] [14] [] t224120 = true := by
  decide +kernel
def t215938 : CertTree := (.branch false t224125 [(2,t224126),(7,t224127)])
theorem t215938_ok : checkTreeNode 11 72 14 [4,1,0,10,2,7,6,0,8,3] [] [] t215938 = true := by
  dsimp only [t215938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224125_ok,t224126_ok,t224127_ok]
  decide +kernel
def t215937 : CertTree := (.conflictDup 3 6 6 8)
theorem t215937_ok : checkTreeNode 11 72 14 [4,1,0,7,2,10,6,13,8,3] [] [] t215937 = true := by
  decide +kernel
def t215936 : CertTree := (.conflictDup 0 3 4 7)
theorem t215936_ok : checkTreeNode 11 72 14 [4,1,13,7,2,10,6,0,8,3] [] [] t215936 = true := by
  decide +kernel
def t215935 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215935_ok : checkTreeNode 11 72 14 [4,1,0,7,2,10,6,0,8,3] [13] [] t215935 = true := by
  decide +kernel
def t215934 : CertTree := (.branch false t224123 [(3,t224124)])
theorem t215934_ok : checkTreeNode 11 72 14 [4,1,11,0,2,6,9,13,7,3] [] [] t215934 = true := by
  dsimp only [t215934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224123_ok,t224124_ok]
  decide +kernel
def t215933 : CertTree := (.conflictDup 3 5 5 7)
theorem t215933_ok : checkTreeNode 11 72 14 [4,1,11,13,2,6,9,0,7,3] [] [] t215933 = true := by
  decide +kernel
def t215932 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t215932_ok : checkTreeNode 11 72 14 [4,1,11,0,2,6,9,0,7,3] [13] [] t215932 = true := by
  decide +kernel
def t215931 : CertTree := (.conflictDup 5 7 7 9)
theorem t215931_ok : checkTreeNode 11 72 14 [4,1,0,9,2,6,13,12,7,3] [] [] t215931 = true := by
  decide +kernel
def t215930 : CertTree := (.conflictDup 2 4 7 10)
theorem t215930_ok : checkTreeNode 11 72 14 [4,1,13,9,2,6,0,12,7,3] [] [] t215930 = true := by
  decide +kernel
def t215929 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215929_ok : checkTreeNode 11 72 14 [4,1,0,9,2,6,0,12,7,3] [13] [] t215929 = true := by
  decide +kernel
def t215928 : CertTree := (.conflictDup 4 7 7 9)
theorem t215928_ok : checkTreeNode 11 72 14 [4,1,0,9,2,6,12,13,7,3] [] [] t215928 = true := by
  decide +kernel
def t215927 : CertTree := (.conflictDup 0 3 5 7)
theorem t215927_ok : checkTreeNode 11 72 14 [4,1,13,9,2,6,12,0,7,3] [] [] t215927 = true := by
  decide +kernel
def t215926 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t215926_ok : checkTreeNode 11 72 14 [4,1,0,9,2,6,12,0,7,3] [13] [] t215926 = true := by
  decide +kernel
def t215925 : CertTree := (.conflictDup 5 7 7 10)
theorem t215925_ok : checkTreeNode 11 72 14 [4,1,10,0,2,6,13,7,9,3] [] [] t215925 = true := by
  decide +kernel
def t215924 : CertTree := (.conflictDup 0 3 3 5)
theorem t215924_ok : checkTreeNode 11 72 14 [4,1,10,13,2,6,0,7,9,3] [] [] t215924 = true := by
  decide +kernel
def t215923 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t215923_ok : checkTreeNode 11 72 14 [4,1,10,0,2,6,0,7,9,3] [13] [] t215923 = true := by
  decide +kernel
def t215922 : CertTree := (.advance 8 10 t224122)
theorem t215922_ok : checkTreeNode 11 72 14 [4,1,0,10,2,6,7,9,11,3] [] [] t215922 = true := by
  dsimp only [t215922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224122_ok]
  decide +kernel
def t215921 : CertTree := (.conflictDup 5 7 7 10)
theorem t215921_ok : checkTreeNode 11 72 14 [4,1,0,6,2,9,13,12,7,3] [] [] t215921 = true := by
  decide +kernel
def t215920 : CertTree := (.conflictDup 1 5 7 10)
theorem t215920_ok : checkTreeNode 11 72 14 [4,1,13,6,2,9,0,12,7,3] [] [] t215920 = true := by
  decide +kernel
def t215919 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t215919_ok : checkTreeNode 11 72 14 [4,1,0,6,2,9,0,12,7,3] [13] [] t215919 = true := by
  decide +kernel
def t215918 : CertTree := (.conflictDup 4 7 7 10)
theorem t215918_ok : checkTreeNode 11 72 14 [4,1,0,6,2,9,12,13,7,3] [] [] t215918 = true := by
  decide +kernel
def t215917 : CertTree := (.conflictDup 2 5 5 7)
theorem t215917_ok : checkTreeNode 11 72 14 [4,1,13,6,2,9,12,0,7,3] [] [] t215917 = true := by
  decide +kernel
def t215916 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t215916_ok : checkTreeNode 11 72 14 [4,1,0,6,2,9,12,0,7,3] [13] [] t215916 = true := by
  decide +kernel
def t215915 : CertTree := (.conflictDup 1 3 8 10)
theorem t215915_ok : checkTreeNode 11 72 14 [4,1,13,6,2,10,7,9,11,3] [] [] t215915 = true := by
  decide +kernel
def t215914 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215914_ok : checkTreeNode 11 72 14 [4,1,0,6,2,10,7,9,11,3] [13] [] t215914 = true := by
  decide +kernel
def t215913 : CertTree := (.branch false t224120 [(2,t224121)])
theorem t215913_ok : checkTreeNode 11 72 14 [4,1,0,6,2,9,7,12,10,3] [] [] t215913 = true := by
  dsimp only [t215913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224120_ok,t224121_ok]
  decide +kernel
def t199362 : CertTree := (.conflictDup 5 7 7 10)
theorem t199362_ok : checkTreeNode 11 72 13 [4,1,0,9,2,12,6,8,7,3] [] [] t199362 = true := by
  decide +kernel
def t199361 : CertTree := (.conflictDup 1 5 6 10)
theorem t199361_ok : checkTreeNode 11 72 13 [4,1,12,9,2,0,6,8,7,3] [] [] t199361 = true := by
  decide +kernel
def t199360 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199360_ok : checkTreeNode 11 72 13 [4,1,0,9,2,0,6,8,7,3] [12] [] t199360 = true := by
  decide +kernel
def t199359 : CertTree := (.conflictDup 5 7 7 9)
theorem t199359_ok : checkTreeNode 11 72 13 [4,1,8,0,2,12,6,11,7,3] [] [] t199359 = true := by
  decide +kernel
def t199358 : CertTree := (.conflictDup 1 4 7 10)
theorem t199358_ok : checkTreeNode 11 72 13 [4,1,8,12,2,0,6,11,7,3] [] [] t199358 = true := by
  decide +kernel
def t199357 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199357_ok : checkTreeNode 11 72 13 [4,1,8,0,2,0,6,11,7,3] [12] [] t199357 = true := by
  decide +kernel
def t199356 : CertTree := (.conflictDup 5 7 7 10)
theorem t199356_ok : checkTreeNode 11 72 13 [4,1,9,0,2,12,6,7,8,3] [] [] t199356 = true := by
  decide +kernel
def t199355 : CertTree := (.conflictDup 1 5 6 10)
theorem t199355_ok : checkTreeNode 11 72 13 [4,1,9,12,2,0,6,7,8,3] [] [] t199355 = true := by
  decide +kernel
def t199354 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199354_ok : checkTreeNode 11 72 13 [4,1,9,0,2,0,6,7,8,3] [12] [] t199354 = true := by
  decide +kernel
def t199353 : CertTree := (.conflictDup 5 7 8 10)
theorem t199353_ok : checkTreeNode 11 72 13 [4,1,0,8,2,9,6,7,12,3] [] [] t199353 = true := by
  decide +kernel
def t199352 : CertTree := (.conflictDup 1 3 6 8)
theorem t199352_ok : checkTreeNode 11 72 13 [4,1,12,8,2,9,6,7,0,3] [] [] t199352 = true := by
  decide +kernel
def t199351 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t199351_ok : checkTreeNode 11 72 13 [4,1,0,8,2,9,6,7,0,3] [12] [] t199351 = true := by
  decide +kernel
def t199350 : CertTree := (.conflictDup 3 6 7 10)
theorem t199350_ok : checkTreeNode 11 72 13 [4,1,0,12,2,7,6,10,8,3] [] [] t199350 = true := by
  decide +kernel
def t199349 : CertTree := (.conflictDup 1 3 5 7)
theorem t199349_ok : checkTreeNode 11 72 13 [4,1,12,0,2,7,6,10,8,3] [] [] t199349 = true := by
  decide +kernel
def t199348 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199348_ok : checkTreeNode 11 72 13 [4,1,0,0,2,7,6,10,8,3] [12] [] t199348 = true := by
  decide +kernel
def t199347 : CertTree := (.advance 5 7 t215938)
theorem t199347_ok : checkTreeNode 11 72 13 [4,1,0,10,2,7,6,0,8,3] [] [] t199347 = true := by
  dsimp only [t199347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215938_ok]
  decide +kernel
def t199346 : CertTree := (.conflictDup 3 6 7 10)
theorem t199346_ok : checkTreeNode 11 72 13 [4,1,0,7,2,12,6,10,8,3] [] [] t199346 = true := by
  decide +kernel
def t199345 : CertTree := (.conflictDup 2 5 7 10)
theorem t199345_ok : checkTreeNode 11 72 13 [4,1,12,7,2,0,6,10,8,3] [] [] t199345 = true := by
  decide +kernel
def t199344 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199344_ok : checkTreeNode 11 72 13 [4,1,0,7,2,0,6,10,8,3] [12] [] t199344 = true := by
  decide +kernel
def t199343 : CertTree := (.branch false t215935 [(2,t215936),(7,t215937)])
theorem t199343_ok : checkTreeNode 11 72 13 [4,1,0,7,2,10,6,0,8,3] [] [] t199343 = true := by
  dsimp only [t199343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215935_ok,t215936_ok,t215937_ok]
  decide +kernel
def t199342 : CertTree := (.conflictDup 3 6 6 8)
theorem t199342_ok : checkTreeNode 11 72 13 [4,1,0,12,2,6,9,11,7,3] [] [] t199342 = true := by
  decide +kernel
def t199341 : CertTree := (.conflictDup 0 3 4 7)
theorem t199341_ok : checkTreeNode 11 72 13 [4,1,12,0,2,6,9,11,7,3] [] [] t199341 = true := by
  decide +kernel
def t199340 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199340_ok : checkTreeNode 11 72 13 [4,1,0,0,2,6,9,11,7,3] [12] [] t199340 = true := by
  decide +kernel
def t199339 : CertTree := (.conflictDup 3 6 7 9)
theorem t199339_ok : checkTreeNode 11 72 13 [4,1,0,11,2,6,9,12,7,3] [] [] t199339 = true := by
  decide +kernel
def t199338 : CertTree := (.conflictDup 0 3 4 7)
theorem t199338_ok : checkTreeNode 11 72 13 [4,1,12,11,2,6,9,0,7,3] [] [] t199338 = true := by
  decide +kernel
def t199337 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199337_ok : checkTreeNode 11 72 13 [4,1,0,11,2,6,9,0,7,3] [12] [] t199337 = true := by
  decide +kernel
def t199336 : CertTree := (.branch false t215932 [(3,t215933),(7,t215934)])
theorem t199336_ok : checkTreeNode 11 72 13 [4,1,11,0,2,6,9,0,7,3] [] [] t199336 = true := by
  dsimp only [t199336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215932_ok,t215933_ok,t215934_ok]
  decide +kernel
def t199335 : CertTree := (.branch false t215929 [(2,t215930),(6,t215931)])
theorem t199335_ok : checkTreeNode 11 72 13 [4,1,0,9,2,6,0,12,7,3] [] [] t199335 = true := by
  dsimp only [t199335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215929_ok,t215930_ok,t215931_ok]
  decide +kernel
def t199334 : CertTree := (.branch false t215926 [(2,t215927),(7,t215928)])
theorem t199334_ok : checkTreeNode 11 72 13 [4,1,0,9,2,6,12,0,7,3] [] [] t199334 = true := by
  dsimp only [t199334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215926_ok,t215927_ok,t215928_ok]
  decide +kernel
def t199333 : CertTree := (.conflictDup 0 3 3 6)
theorem t199333_ok : checkTreeNode 11 72 13 [4,1,12,9,2,6,0,0,7,3] [] [] t199333 = true := by
  decide +kernel
def t199332 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t199332_ok : checkTreeNode 11 72 13 [4,1,0,9,2,6,0,0,7,3] [12] [] t199332 = true := by
  decide +kernel
def t199331 : CertTree := (.branch false t215923 [(3,t215924),(6,t215925)])
theorem t199331_ok : checkTreeNode 11 72 13 [4,1,10,0,2,6,0,7,9,3] [] [] t199331 = true := by
  dsimp only [t199331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215923_ok,t215924_ok,t215925_ok]
  decide +kernel
def t199330 : CertTree := (.conflictDup 4 7 7 9)
theorem t199330_ok : checkTreeNode 11 72 13 [4,1,9,0,2,6,11,7,12,3] [] [] t199330 = true := by
  decide +kernel
def t199329 : CertTree := (.conflictDup 1 5 5 8)
theorem t199329_ok : checkTreeNode 11 72 13 [4,1,9,12,2,6,11,7,0,3] [] [] t199329 = true := by
  decide +kernel
def t199328 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t199328_ok : checkTreeNode 11 72 13 [4,1,9,0,2,6,11,7,0,3] [12] [] t199328 = true := by
  decide +kernel
def t199327 : CertTree := (.advance 5 7 t215922)
theorem t199327_ok : checkTreeNode 11 72 13 [4,1,0,10,2,6,7,9,11,3] [] [] t199327 = true := by
  dsimp only [t199327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215922_ok]
  decide +kernel
def t199326 : CertTree := (.conflictDup 3 6 6 8)
theorem t199326_ok : checkTreeNode 11 72 13 [4,1,0,6,2,12,11,9,7,3] [] [] t199326 = true := by
  decide +kernel
def t199325 : CertTree := (.conflictDup 1 4 7 10)
theorem t199325_ok : checkTreeNode 11 72 13 [4,1,12,6,2,0,11,9,7,3] [] [] t199325 = true := by
  decide +kernel
def t199324 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t199324_ok : checkTreeNode 11 72 13 [4,1,0,6,2,0,11,9,7,3] [12] [] t199324 = true := by
  decide +kernel
def t199323 : CertTree := (.conflictDup 5 7 7 10)
theorem t199323_ok : checkTreeNode 11 72 13 [4,1,0,6,2,12,9,11,7,3] [] [] t199323 = true := by
  decide +kernel
def t199322 : CertTree := (.conflictDup 1 5 7 10)
theorem t199322_ok : checkTreeNode 11 72 13 [4,1,12,6,2,0,9,11,7,3] [] [] t199322 = true := by
  decide +kernel
def t199321 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t199321_ok : checkTreeNode 11 72 13 [4,1,0,6,2,0,9,11,7,3] [12] [] t199321 = true := by
  decide +kernel
def t199320 : CertTree := (.conflictDup 4 7 7 10)
theorem t199320_ok : checkTreeNode 11 72 13 [4,1,0,6,2,11,9,12,7,3] [] [] t199320 = true := by
  decide +kernel
def t199319 : CertTree := (.conflictDup 2 5 5 7)
theorem t199319_ok : checkTreeNode 11 72 13 [4,1,12,6,2,11,9,0,7,3] [] [] t199319 = true := by
  decide +kernel
def t199318 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199318_ok : checkTreeNode 11 72 13 [4,1,0,6,2,11,9,0,7,3] [12] [] t199318 = true := by
  decide +kernel
def t199317 : CertTree := (.branch false t215919 [(2,t215920),(6,t215921)])
theorem t199317_ok : checkTreeNode 11 72 13 [4,1,0,6,2,9,0,12,7,3] [] [] t199317 = true := by
  dsimp only [t199317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215919_ok,t215920_ok,t215921_ok]
  decide +kernel
def t199316 : CertTree := (.branch false t215916 [(2,t215917),(7,t215918)])
theorem t199316_ok : checkTreeNode 11 72 13 [4,1,0,6,2,9,12,0,7,3] [] [] t199316 = true := by
  dsimp only [t199316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215916_ok,t215917_ok,t215918_ok]
  decide +kernel
def t199315 : CertTree := (.conflictDup 0 3 3 6)
theorem t199315_ok : checkTreeNode 11 72 13 [4,1,12,6,2,9,0,0,7,3] [] [] t199315 = true := by
  decide +kernel
def t199314 : CertTree := (.dual 9997 [(571,p 0x2aa94730a39439c834618830c2),(858,p 0x153c739839ca1c318818c2),(285,p 0x21080e18c4),(286,p 0x4210)] [])
theorem t199314_ok : checkTreeNode 11 72 13 [4,1,0,6,2,9,0,0,7,3] [12] [] t199314 = true := by
  decide +kernel
def t199313 : CertTree := (.branch false t215914 [(2,t215915)])
theorem t199313_ok : checkTreeNode 11 72 13 [4,1,0,6,2,10,7,9,11,3] [] [] t199313 = true := by
  dsimp only [t199313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215914_ok,t215915_ok]
  decide +kernel
def t199312 : CertTree := (.advance 8 10 t215913)
theorem t199312_ok : checkTreeNode 11 72 13 [4,1,0,6,2,9,7,12,10,3] [] [] t199312 = true := by
  dsimp only [t199312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215913_ok]
  decide +kernel
def t199311 : CertTree := (.conflictDup 1 3 8 10)
theorem t199311_ok : checkTreeNode 11 72 13 [4,1,12,6,2,9,7,0,10,3] [] [] t199311 = true := by
  decide +kernel
def t199310 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199310_ok : checkTreeNode 11 72 13 [4,1,0,6,2,9,7,0,10,3] [12] [] t199310 = true := by
  decide +kernel
def t172098 : CertTree := (.branch false t199360 [(2,t199361),(5,t199362)])
theorem t172098_ok : checkTreeNode 11 72 12 [4,1,0,9,2,0,6,8,7,3] [] [] t172098 = true := by
  dsimp only [t172098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199360_ok,t199361_ok,t199362_ok]
  decide +kernel
def t172097 : CertTree := (.branch false t199357 [(3,t199358),(5,t199359)])
theorem t172097_ok : checkTreeNode 11 72 12 [4,1,8,0,2,0,6,11,7,3] [] [] t172097 = true := by
  dsimp only [t172097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199357_ok,t199358_ok,t199359_ok]
  decide +kernel
def t172096 : CertTree := (.conflictDup 0 3 4 6)
theorem t172096_ok : checkTreeNode 11 72 12 [4,1,8,0,2,11,6,0,7,3] [] [] t172096 = true := by
  decide +kernel
def t172095 : CertTree := (.conflictDup 0 3 3 5)
theorem t172095_ok : checkTreeNode 11 72 12 [4,1,8,11,2,0,6,0,7,3] [] [] t172095 = true := by
  decide +kernel
def t172094 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t172094_ok : checkTreeNode 11 72 12 [4,1,8,0,2,0,6,0,7,3] [11] [] t172094 = true := by
  decide +kernel
def t172093 : CertTree := (.branch false t199354 [(3,t199355),(5,t199356)])
theorem t172093_ok : checkTreeNode 11 72 12 [4,1,9,0,2,0,6,7,8,3] [] [] t172093 = true := by
  dsimp only [t172093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199354_ok,t199355_ok,t199356_ok]
  decide +kernel
def t172092 : CertTree := (.conflictDup 4 7 7 10)
theorem t172092_ok : checkTreeNode 11 72 12 [4,1,0,8,2,11,6,7,9,3] [] [] t172092 = true := by
  decide +kernel
def t172091 : CertTree := (.conflictDup 1 3 8 10)
theorem t172091_ok : checkTreeNode 11 72 12 [4,1,11,8,2,0,6,7,9,3] [] [] t172091 = true := by
  decide +kernel
def t172090 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172090_ok : checkTreeNode 11 72 12 [4,1,0,8,2,0,6,7,9,3] [11] [] t172090 = true := by
  decide +kernel
def t172089 : CertTree := (.branch false t199351 [(2,t199352),(8,t199353)])
theorem t172089_ok : checkTreeNode 11 72 12 [4,1,0,8,2,9,6,7,0,3] [] [] t172089 = true := by
  dsimp only [t172089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199351_ok,t199352_ok,t199353_ok]
  decide +kernel
def t172088 : CertTree := (.branch false t199348 [(2,t199349),(3,t199350)])
theorem t172088_ok : checkTreeNode 11 72 12 [4,1,0,0,2,7,6,10,8,3] [] [] t172088 = true := by
  dsimp only [t172088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199348_ok,t199349_ok,t199350_ok]
  decide +kernel
def t172087 : CertTree := (.advance 3 5 t199347)
theorem t172087_ok : checkTreeNode 11 72 12 [4,1,0,10,2,7,6,0,8,3] [] [] t172087 = true := by
  dsimp only [t172087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199347_ok]
  decide +kernel
def t172086 : CertTree := (.branch false t199344 [(2,t199345),(5,t199346)])
theorem t172086_ok : checkTreeNode 11 72 12 [4,1,0,7,2,0,6,10,8,3] [] [] t172086 = true := by
  dsimp only [t172086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199344_ok,t199345_ok,t199346_ok]
  decide +kernel
def t172085 : CertTree := (.advance 4 6 t199343)
theorem t172085_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,6,0,8,3] [] [] t172085 = true := by
  dsimp only [t172085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199343_ok]
  decide +kernel
def t172084 : CertTree := (.conflictDup 4 6 8 10)
theorem t172084_ok : checkTreeNode 11 72 12 [4,1,0,7,2,11,6,8,10,3] [] [] t172084 = true := by
  decide +kernel
def t172083 : CertTree := (.conflictDup 1 5 7 10)
theorem t172083_ok : checkTreeNode 11 72 12 [4,1,11,7,2,0,6,8,10,3] [] [] t172083 = true := by
  decide +kernel
def t172082 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172082_ok : checkTreeNode 11 72 12 [4,1,0,7,2,0,6,8,10,3] [11] [] t172082 = true := by
  decide +kernel
def t172081 : CertTree := (.conflictDup 6 8 8 10)
theorem t172081_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,6,8,11,3] [] [] t172081 = true := by
  decide +kernel
def t172080 : CertTree := (.conflictDup 0 3 5 7)
theorem t172080_ok : checkTreeNode 11 72 12 [4,1,11,7,2,10,6,8,0,3] [] [] t172080 = true := by
  decide +kernel
def t172079 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172079_ok : checkTreeNode 11 72 12 [4,1,0,7,2,10,6,8,0,3] [11] [] t172079 = true := by
  decide +kernel
def t172078 : CertTree := (.conflictDup 4 6 8 10)
theorem t172078_ok : checkTreeNode 11 72 12 [4,1,7,0,2,11,6,9,10,3] [] [] t172078 = true := by
  decide +kernel
def t172077 : CertTree := (.conflictDup 3 5 8 10)
theorem t172077_ok : checkTreeNode 11 72 12 [4,1,7,11,2,0,6,9,10,3] [] [] t172077 = true := by
  decide +kernel
def t172076 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t172076_ok : checkTreeNode 11 72 12 [4,1,7,0,2,0,6,9,10,3] [11] [] t172076 = true := by
  decide +kernel
def t172075 : CertTree := (.conflictDup 4 7 7 10)
theorem t172075_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,11,9,7,3] [] [] t172075 = true := by
  decide +kernel
def t172074 : CertTree := (.conflictDup 3 6 7 10)
theorem t172074_ok : checkTreeNode 11 72 12 [4,1,0,11,2,6,0,9,7,3] [] [] t172074 = true := by
  decide +kernel
def t172073 : CertTree := (.conflictDup 0 3 7 9)
theorem t172073_ok : checkTreeNode 11 72 12 [4,1,11,0,2,6,0,9,7,3] [] [] t172073 = true := by
  decide +kernel
def t172072 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t172072_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,0,9,7,3] [11] [] t172072 = true := by
  decide +kernel
def t172071 : CertTree := (.branch false t199340 [(2,t199341),(3,t199342)])
theorem t172071_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,9,11,7,3] [] [] t172071 = true := by
  dsimp only [t172071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199340_ok,t199341_ok,t199342_ok]
  decide +kernel
def t172070 : CertTree := (.branch false t199337 [(2,t199338),(7,t199339)])
theorem t172070_ok : checkTreeNode 11 72 12 [4,1,0,11,2,6,9,0,7,3] [] [] t172070 = true := by
  dsimp only [t172070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199337_ok,t199338_ok,t199339_ok]
  decide +kernel
def t172069 : CertTree := (.advance 1 3 t199336)
theorem t172069_ok : checkTreeNode 11 72 12 [4,1,11,0,2,6,9,0,7,3] [] [] t172069 = true := by
  dsimp only [t172069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199336_ok]
  decide +kernel
def t172068 : CertTree := (.dual 10 [(2,p 0xa90838d1c318818c2),(1,p 0x10840b1c318818c2),(1,p 0x21081618c6)] [])
theorem t172068_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,9,0,7,3] [11] [] t172068 = true := by
  decide +kernel
def t172067 : CertTree := (.branch false t199332 [(2,t199333),(6,t199334),(7,t199335)])
theorem t172067_ok : checkTreeNode 11 72 12 [4,1,0,9,2,6,0,0,7,3] [] [] t172067 = true := by
  dsimp only [t172067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199332_ok,t199333_ok,t199334_ok,t199335_ok]
  decide +kernel
def t172066 : CertTree := (.advance 8 10 t199331)
theorem t172066_ok : checkTreeNode 11 72 12 [4,1,10,0,2,6,0,7,9,3] [] [] t172066 = true := by
  dsimp only [t172066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199331_ok]
  decide +kernel
def t172065 : CertTree := (.conflictDup 3 6 7 9)
theorem t172065_ok : checkTreeNode 11 72 12 [4,1,0,10,2,6,9,7,11,3] [] [] t172065 = true := by
  decide +kernel
def t172064 : CertTree := (.conflictDup 0 3 6 8)
theorem t172064_ok : checkTreeNode 11 72 12 [4,1,11,10,2,6,9,7,0,3] [] [] t172064 = true := by
  decide +kernel
def t172063 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172063_ok : checkTreeNode 11 72 12 [4,1,0,10,2,6,9,7,0,3] [11] [] t172063 = true := by
  decide +kernel
def t172062 : CertTree := (.conflictDup 0 3 8 10)
theorem t172062_ok : checkTreeNode 11 72 12 [4,1,9,0,2,6,0,7,11,3] [] [] t172062 = true := by
  decide +kernel
def t172061 : CertTree := (.branch false t199328 [(3,t199329),(8,t199330)])
theorem t172061_ok : checkTreeNode 11 72 12 [4,1,9,0,2,6,11,7,0,3] [] [] t172061 = true := by
  dsimp only [t172061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199328_ok,t199329_ok,t199330_ok]
  decide +kernel
def t172060 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t172060_ok : checkTreeNode 11 72 12 [4,1,9,11,2,6,0,7,0,3] [] [] t172060 = true := by
  decide +kernel
def t172059 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t172059_ok : checkTreeNode 11 72 12 [4,1,9,0,2,6,0,7,0,3] [11] [] t172059 = true := by
  decide +kernel
def t172058 : CertTree := (.conflictDup 3 6 7 9)
theorem t172058_ok : checkTreeNode 11 72 12 [4,1,0,11,2,6,7,10,9,3] [] [] t172058 = true := by
  decide +kernel
def t172057 : CertTree := (.conflictDup 1 3 8 10)
theorem t172057_ok : checkTreeNode 11 72 12 [4,1,11,0,2,6,7,10,9,3] [] [] t172057 = true := by
  decide +kernel
def t172056 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t172056_ok : checkTreeNode 11 72 12 [4,1,0,0,2,6,7,10,9,3] [11] [] t172056 = true := by
  decide +kernel
def t172055 : CertTree := (.advance 3 5 t199327)
theorem t172055_ok : checkTreeNode 11 72 12 [4,1,0,10,2,6,7,9,11,3] [] [] t172055 = true := by
  dsimp only [t172055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199327_ok]
  decide +kernel
def t172054 : CertTree := (.conflictDup 0 3 6 8)
theorem t172054_ok : checkTreeNode 11 72 12 [4,1,11,10,2,6,7,9,0,3] [] [] t172054 = true := by
  decide +kernel
def t172053 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172053_ok : checkTreeNode 11 72 12 [4,1,0,10,2,6,7,9,0,3] [11] [] t172053 = true := by
  decide +kernel
def t172052 : CertTree := (.branch false t199324 [(2,t199325),(5,t199326)])
theorem t172052_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,11,9,7,3] [] [] t172052 = true := by
  dsimp only [t172052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199324_ok,t199325_ok,t199326_ok]
  decide +kernel
def t172051 : CertTree := (.conflictDup 3 6 7 10)
theorem t172051_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,0,9,7,3] [] [] t172051 = true := by
  decide +kernel
def t172050 : CertTree := (.conflictDup 2 5 7 10)
theorem t172050_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,0,9,7,3] [] [] t172050 = true := by
  decide +kernel
def t172049 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t172049_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,0,9,7,3] [11] [] t172049 = true := by
  decide +kernel
def t172048 : CertTree := (.branch false t199321 [(2,t199322),(5,t199323)])
theorem t172048_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,9,11,7,3] [] [] t172048 = true := by
  dsimp only [t172048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199321_ok,t199322_ok,t199323_ok]
  decide +kernel
def t172047 : CertTree := (.branch false t199318 [(2,t199319),(7,t199320)])
theorem t172047_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,9,0,7,3] [] [] t172047 = true := by
  dsimp only [t172047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199318_ok,t199319_ok,t199320_ok]
  decide +kernel
def t172046 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t172046_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,9,0,7,3] [] [] t172046 = true := by
  decide +kernel
def t172045 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t172045_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,9,0,7,3] [11] [] t172045 = true := by
  decide +kernel
def t172044 : CertTree := (.branch false t199314 [(2,t199315),(6,t199316),(7,t199317)])
theorem t172044_ok : checkTreeNode 11 72 12 [4,1,0,6,2,9,0,0,7,3] [] [] t172044 = true := by
  dsimp only [t172044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199314_ok,t199315_ok,t199316_ok,t199317_ok]
  decide +kernel
def t172043 : CertTree := (.conflictDup 3 6 7 10)
theorem t172043_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,10,7,9,3] [] [] t172043 = true := by
  decide +kernel
def t172042 : CertTree := (.conflictDup 1 3 8 10)
theorem t172042_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,10,7,9,3] [] [] t172042 = true := by
  decide +kernel
def t172041 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172041_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,10,7,9,3] [11] [] t172041 = true := by
  decide +kernel
def t172040 : CertTree := (.conflictDup 4 6 8 10)
theorem t172040_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,9,7,10,3] [] [] t172040 = true := by
  decide +kernel
def t172039 : CertTree := (.conflictDup 1 5 7 10)
theorem t172039_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,9,7,10,3] [] [] t172039 = true := by
  decide +kernel
def t172038 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172038_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,9,7,10,3] [11] [] t172038 = true := by
  decide +kernel
def t172037 : CertTree := (.conflictDup 4 7 7 10)
theorem t172037_ok : checkTreeNode 11 72 12 [4,1,0,6,2,10,9,7,11,3] [] [] t172037 = true := by
  decide +kernel
def t172036 : CertTree := (.conflictDup 0 3 6 8)
theorem t172036_ok : checkTreeNode 11 72 12 [4,1,11,6,2,10,9,7,0,3] [] [] t172036 = true := by
  decide +kernel
def t172035 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172035_ok : checkTreeNode 11 72 12 [4,1,0,6,2,10,9,7,0,3] [11] [] t172035 = true := by
  decide +kernel
def t172034 : CertTree := (.conflictDup 3 6 7 9)
theorem t172034_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,7,10,9,3] [] [] t172034 = true := by
  decide +kernel
def t172033 : CertTree := (.conflictDup 1 3 8 10)
theorem t172033_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,7,10,9,3] [] [] t172033 = true := by
  decide +kernel
def t172032 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172032_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,7,10,9,3] [11] [] t172032 = true := by
  decide +kernel
def t172031 : CertTree := (.conflictDup 4 6 8 10)
theorem t172031_ok : checkTreeNode 11 72 12 [4,1,0,6,2,11,7,9,10,3] [] [] t172031 = true := by
  decide +kernel
def t172030 : CertTree := (.conflictDup 0 4 7 10)
theorem t172030_ok : checkTreeNode 11 72 12 [4,1,11,6,2,0,7,9,10,3] [] [] t172030 = true := by
  decide +kernel
def t172029 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t172029_ok : checkTreeNode 11 72 12 [4,1,0,6,2,0,7,9,10,3] [11] [] t172029 = true := by
  decide +kernel
def t172028 : CertTree := (.advance 4 6 t199313)
theorem t172028_ok : checkTreeNode 11 72 12 [4,1,0,6,2,10,7,9,11,3] [] [] t172028 = true := by
  dsimp only [t172028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199313_ok]
  decide +kernel
def t172027 : CertTree := (.conflictDup 0 3 6 8)
theorem t172027_ok : checkTreeNode 11 72 12 [4,1,11,6,2,10,7,9,0,3] [] [] t172027 = true := by
  decide +kernel
def t172026 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t172026_ok : checkTreeNode 11 72 12 [4,1,0,6,2,10,7,9,0,3] [11] [] t172026 = true := by
  decide +kernel
def t172025 : CertTree := (.branch false t199310 [(2,t199311),(7,t199312)])
theorem t172025_ok : checkTreeNode 11 72 12 [4,1,0,6,2,9,7,0,10,3] [] [] t172025 = true := by
  dsimp only [t172025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199310_ok,t199311_ok,t199312_ok]
  decide +kernel
def t136817 : CertTree := (.advance 3 5 t172098)
theorem t136817_ok : checkTreeNode 11 72 11 [4,1,0,9,2,0,6,8,7,3] [] [] t136817 = true := by
  dsimp only [t136817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172098_ok]
  decide +kernel
def t136816 : CertTree := (.branch false t172094 [(3,t172095),(5,t172096),(7,t172097)])
theorem t136816_ok : checkTreeNode 11 72 11 [4,1,8,0,2,0,6,0,7,3] [] [] t136816 = true := by
  dsimp only [t136816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172094_ok,t172095_ok,t172096_ok,t172097_ok]
  decide +kernel
def t136815 : CertTree := (.advance 8 10 t172093)
theorem t136815_ok : checkTreeNode 11 72 11 [4,1,9,0,2,0,6,7,8,3] [] [] t136815 = true := by
  dsimp only [t136815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172093_ok]
  decide +kernel
def t136814 : CertTree := (.branch false t172090 [(2,t172091),(5,t172092)])
theorem t136814_ok : checkTreeNode 11 72 11 [4,1,0,8,2,0,6,7,9,3] [] [] t136814 = true := by
  dsimp only [t136814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172090_ok,t172091_ok,t172092_ok]
  decide +kernel
def t136813 : CertTree := (.advance 4 6 t172089)
theorem t136813_ok : checkTreeNode 11 72 11 [4,1,0,8,2,9,6,7,0,3] [] [] t136813 = true := by
  dsimp only [t136813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172089_ok]
  decide +kernel
def t136812 : CertTree := (.advance 8 10 t172088)
theorem t136812_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,6,10,8,3] [] [] t136812 = true := by
  dsimp only [t136812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172088_ok]
  decide +kernel
def t136811 : CertTree := (.advance 8 10 t172087)
theorem t136811_ok : checkTreeNode 11 72 11 [4,1,0,10,2,7,6,0,8,3] [] [] t136811 = true := by
  dsimp only [t136811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172087_ok]
  decide +kernel
def t136810 : CertTree := (.conflictDup 1 3 8 10)
theorem t136810_ok : checkTreeNode 11 72 11 [4,1,10,0,2,7,6,0,8,3] [] [] t136810 = true := by
  decide +kernel
def t136809 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136809_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,6,0,8,3] [10] [] t136809 = true := by
  decide +kernel
def t136808 : CertTree := (.conflictDup 5 7 8 10)
theorem t136808_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,6,8,10,3] [] [] t136808 = true := by
  decide +kernel
def t136807 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t136807_ok : checkTreeNode 11 72 11 [4,1,0,10,2,7,6,8,0,3] [] [] t136807 = true := by
  decide +kernel
def t136806 : CertTree := (.conflictDup 0 3 4 7)
theorem t136806_ok : checkTreeNode 11 72 11 [4,1,10,0,2,7,6,8,0,3] [] [] t136806 = true := by
  decide +kernel
def t136805 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136805_ok : checkTreeNode 11 72 11 [4,1,0,0,2,7,6,8,0,3] [10] [] t136805 = true := by
  decide +kernel
def t136804 : CertTree := (.advance 8 10 t172086)
theorem t136804_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,6,10,8,3] [] [] t136804 = true := by
  dsimp only [t136804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172086_ok]
  decide +kernel
def t136803 : CertTree := (.advance 8 10 t172085)
theorem t136803_ok : checkTreeNode 11 72 11 [4,1,0,7,2,10,6,0,8,3] [] [] t136803 = true := by
  dsimp only [t136803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172085_ok]
  decide +kernel
def t136802 : CertTree := (.conflictDup 1 3 8 10)
theorem t136802_ok : checkTreeNode 11 72 11 [4,1,10,7,2,0,6,0,8,3] [] [] t136802 = true := by
  decide +kernel
def t136801 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t136801_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,6,0,8,3] [10] [] t136801 = true := by
  decide +kernel
def t136800 : CertTree := (.branch false t172082 [(2,t172083),(5,t172084)])
theorem t136800_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,6,8,10,3] [] [] t136800 = true := by
  dsimp only [t136800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172082_ok,t172083_ok,t172084_ok]
  decide +kernel
def t136799 : CertTree := (.branch false t172079 [(2,t172080),(8,t172081)])
theorem t136799_ok : checkTreeNode 11 72 11 [4,1,0,7,2,10,6,8,0,3] [] [] t136799 = true := by
  dsimp only [t136799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172079_ok,t172080_ok,t172081_ok]
  decide +kernel
def t136798 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t136798_ok : checkTreeNode 11 72 11 [4,1,10,7,2,0,6,8,0,3] [] [] t136798 = true := by
  decide +kernel
def t136797 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136797_ok : checkTreeNode 11 72 11 [4,1,0,7,2,0,6,8,0,3] [10] [] t136797 = true := by
  decide +kernel
def t136796 : CertTree := (.branch false t172076 [(3,t172077),(5,t172078)])
theorem t136796_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,6,9,10,3] [] [] t136796 = true := by
  dsimp only [t136796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172076_ok,t172077_ok,t172078_ok]
  decide +kernel
def t136795 : CertTree := (.conflictDup 0 3 4 6)
theorem t136795_ok : checkTreeNode 11 72 11 [4,1,7,0,2,10,6,9,0,3] [] [] t136795 = true := by
  decide +kernel
def t136794 : CertTree := (.conflictDup 0 3 3 5)
theorem t136794_ok : checkTreeNode 11 72 11 [4,1,7,10,2,0,6,9,0,3] [] [] t136794 = true := by
  decide +kernel
def t136793 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t136793_ok : checkTreeNode 11 72 11 [4,1,7,0,2,0,6,9,0,3] [10] [] t136793 = true := by
  decide +kernel
def t136792 : CertTree := (.branch false t172072 [(2,t172073),(3,t172074),(6,t172075)])
theorem t136792_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,0,9,7,3] [] [] t136792 = true := by
  dsimp only [t136792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172072_ok,t172073_ok,t172074_ok,t172075_ok]
  decide +kernel
def t136791 : CertTree := (.branch false t172068 [(2,t172069),(3,t172070),(7,t172071)])
theorem t136791_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,9,0,7,3] [] [] t136791 = true := by
  dsimp only [t136791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172068_ok,t172069_ok,t172070_ok,t172071_ok]
  decide +kernel
def t136790 : CertTree := (.advance 3 5 t172067)
theorem t136790_ok : checkTreeNode 11 72 11 [4,1,0,9,2,6,0,0,7,3] [] [] t136790 = true := by
  dsimp only [t136790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172067_ok]
  decide +kernel
def t136789 : CertTree := (.conflictDup 5 7 7 9)
theorem t136789_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,10,7,9,3] [] [] t136789 = true := by
  decide +kernel
def t136788 : CertTree := (.conflictDup 3 5 8 10)
theorem t136788_ok : checkTreeNode 11 72 11 [4,1,0,10,2,6,0,7,9,3] [] [] t136788 = true := by
  decide +kernel
def t136787 : CertTree := (.advance 1 3 t172066)
theorem t136787_ok : checkTreeNode 11 72 11 [4,1,10,0,2,6,0,7,9,3] [] [] t136787 = true := by
  dsimp only [t136787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172066_ok]
  decide +kernel
def t136786 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136786_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,0,7,9,3] [10] [] t136786 = true := by
  decide +kernel
def t136785 : CertTree := (.conflictDup 4 7 7 9)
theorem t136785_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,9,7,10,3] [] [] t136785 = true := by
  decide +kernel
def t136784 : CertTree := (.branch false t172063 [(2,t172064),(8,t172065)])
theorem t136784_ok : checkTreeNode 11 72 11 [4,1,0,10,2,6,9,7,0,3] [] [] t136784 = true := by
  dsimp only [t136784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172063_ok,t172064_ok,t172065_ok]
  decide +kernel
def t136783 : CertTree := (.conflictDup 0 3 5 7)
theorem t136783_ok : checkTreeNode 11 72 11 [4,1,10,0,2,6,9,7,0,3] [] [] t136783 = true := by
  decide +kernel
def t136782 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136782_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,9,7,0,3] [10] [] t136782 = true := by
  decide +kernel
def t136781 : CertTree := (.conflictDup 3 6 7 9)
theorem t136781_ok : checkTreeNode 11 72 11 [4,1,0,9,2,6,0,7,10,3] [] [] t136781 = true := by
  decide +kernel
def t136780 : CertTree := (.conflictDup 3 6 6 8)
theorem t136780_ok : checkTreeNode 11 72 11 [4,1,0,9,2,6,10,7,0,3] [] [] t136780 = true := by
  decide +kernel
def t136779 : CertTree := (.conflictDup 1 3 3 5)
theorem t136779_ok : checkTreeNode 11 72 11 [4,1,10,9,2,6,0,7,0,3] [] [] t136779 = true := by
  decide +kernel
def t136778 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136778_ok : checkTreeNode 11 72 11 [4,1,0,9,2,6,0,7,0,3] [10] [] t136778 = true := by
  decide +kernel
def t136777 : CertTree := (.branch false t172059 [(3,t172060),(6,t172061),(8,t172062)])
theorem t136777_ok : checkTreeNode 11 72 11 [4,1,9,0,2,6,0,7,0,3] [] [] t136777 = true := by
  dsimp only [t136777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172059_ok,t172060_ok,t172061_ok,t172062_ok]
  decide +kernel
def t136776 : CertTree := (.branch false t172056 [(2,t172057),(3,t172058)])
theorem t136776_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,7,10,9,3] [] [] t136776 = true := by
  dsimp only [t136776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172056_ok,t172057_ok,t172058_ok]
  decide +kernel
def t136775 : CertTree := (.conflictDup 3 5 8 10)
theorem t136775_ok : checkTreeNode 11 72 11 [4,1,0,10,2,6,7,0,9,3] [] [] t136775 = true := by
  decide +kernel
def t136774 : CertTree := (.conflictDup 0 3 4 7)
theorem t136774_ok : checkTreeNode 11 72 11 [4,1,10,0,2,6,7,0,9,3] [] [] t136774 = true := by
  decide +kernel
def t136773 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t136773_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,7,0,9,3] [10] [] t136773 = true := by
  decide +kernel
def t136772 : CertTree := (.conflictDup 5 7 8 10)
theorem t136772_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,7,9,10,3] [] [] t136772 = true := by
  decide +kernel
def t136771 : CertTree := (.branch false t172053 [(2,t172054),(8,t172055)])
theorem t136771_ok : checkTreeNode 11 72 11 [4,1,0,10,2,6,7,9,0,3] [] [] t136771 = true := by
  dsimp only [t136771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172053_ok,t172054_ok,t172055_ok]
  decide +kernel
def t136770 : CertTree := (.conflictDup 0 3 4 7)
theorem t136770_ok : checkTreeNode 11 72 11 [4,1,10,0,2,6,7,9,0,3] [] [] t136770 = true := by
  decide +kernel
def t136769 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t136769_ok : checkTreeNode 11 72 11 [4,1,0,0,2,6,7,9,0,3] [10] [] t136769 = true := by
  decide +kernel
def t136768 : CertTree := (.branch false t172049 [(2,t172050),(5,t172051),(6,t172052)])
theorem t136768_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,0,9,7,3] [] [] t136768 = true := by
  dsimp only [t136768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172049_ok,t172050_ok,t172051_ok,t172052_ok]
  decide +kernel
def t136767 : CertTree := (.branch false t172045 [(2,t172046),(5,t172047),(7,t172048)])
theorem t136767_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,9,0,7,3] [] [] t136767 = true := by
  dsimp only [t136767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172045_ok,t172046_ok,t172047_ok,t172048_ok]
  decide +kernel
def t136766 : CertTree := (.advance 4 6 t172044)
theorem t136766_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,0,0,7,3] [] [] t136766 = true := by
  dsimp only [t136766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172044_ok]
  decide +kernel
def t136765 : CertTree := (.branch false t172041 [(2,t172042),(5,t172043)])
theorem t136765_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,10,7,9,3] [] [] t136765 = true := by
  dsimp only [t136765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172041_ok,t172042_ok,t172043_ok]
  decide +kernel
def t136764 : CertTree := (.conflictDup 4 6 8 10)
theorem t136764_ok : checkTreeNode 11 72 11 [4,1,0,6,2,10,0,7,9,3] [] [] t136764 = true := by
  decide +kernel
def t136763 : CertTree := (.conflictDup 1 5 7 10)
theorem t136763_ok : checkTreeNode 11 72 11 [4,1,10,6,2,0,0,7,9,3] [] [] t136763 = true := by
  decide +kernel
def t136762 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t136762_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,0,7,9,3] [10] [] t136762 = true := by
  decide +kernel
def t136761 : CertTree := (.branch false t172038 [(2,t172039),(5,t172040)])
theorem t136761_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,9,7,10,3] [] [] t136761 = true := by
  dsimp only [t136761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172038_ok,t172039_ok,t172040_ok]
  decide +kernel
def t136760 : CertTree := (.branch false t172035 [(2,t172036),(8,t172037)])
theorem t136760_ok : checkTreeNode 11 72 11 [4,1,0,6,2,10,9,7,0,3] [] [] t136760 = true := by
  dsimp only [t136760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172035_ok,t172036_ok,t172037_ok]
  decide +kernel
def t136759 : CertTree := (.conflictDup 2 4 6 8)
theorem t136759_ok : checkTreeNode 11 72 11 [4,1,10,6,2,0,9,7,0,3] [] [] t136759 = true := by
  decide +kernel
def t136758 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136758_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,9,7,0,3] [10] [] t136758 = true := by
  decide +kernel
def t136757 : CertTree := (.conflictDup 3 6 7 9)
theorem t136757_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,0,7,10,3] [] [] t136757 = true := by
  decide +kernel
def t136756 : CertTree := (.conflictDup 3 6 6 8)
theorem t136756_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,10,7,0,3] [] [] t136756 = true := by
  decide +kernel
def t136755 : CertTree := (.conflictDup 1 3 4 6)
theorem t136755_ok : checkTreeNode 11 72 11 [4,1,10,6,2,9,0,7,0,3] [] [] t136755 = true := by
  decide +kernel
def t136754 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t136754_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,0,7,0,3] [10] [] t136754 = true := by
  decide +kernel
def t136753 : CertTree := (.branch false t172032 [(2,t172033),(5,t172034)])
theorem t136753_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,7,10,9,3] [] [] t136753 = true := by
  dsimp only [t136753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172032_ok,t172033_ok,t172034_ok]
  decide +kernel
def t136752 : CertTree := (.conflictDup 4 6 8 10)
theorem t136752_ok : checkTreeNode 11 72 11 [4,1,0,6,2,10,7,0,9,3] [] [] t136752 = true := by
  decide +kernel
def t136751 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t136751_ok : checkTreeNode 11 72 11 [4,1,10,6,2,0,7,0,9,3] [] [] t136751 = true := by
  decide +kernel
def t136750 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t136750_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,7,0,9,3] [10] [] t136750 = true := by
  decide +kernel
def t136749 : CertTree := (.branch false t172029 [(2,t172030),(5,t172031)])
theorem t136749_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,7,9,10,3] [] [] t136749 = true := by
  dsimp only [t136749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172029_ok,t172030_ok,t172031_ok]
  decide +kernel
def t136748 : CertTree := (.branch false t172026 [(2,t172027),(8,t172028)])
theorem t136748_ok : checkTreeNode 11 72 11 [4,1,0,6,2,10,7,9,0,3] [] [] t136748 = true := by
  dsimp only [t136748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172026_ok,t172027_ok,t172028_ok]
  decide +kernel
def t136747 : CertTree := (.conflictDup 2 4 6 8)
theorem t136747_ok : checkTreeNode 11 72 11 [4,1,10,6,2,0,7,9,0,3] [] [] t136747 = true := by
  decide +kernel
def t136746 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t136746_ok : checkTreeNode 11 72 11 [4,1,0,6,2,0,7,9,0,3] [10] [] t136746 = true := by
  decide +kernel
def t136745 : CertTree := (.advance 4 6 t172025)
theorem t136745_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,7,0,10,3] [] [] t136745 = true := by
  dsimp only [t136745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172025_ok]
  decide +kernel
def t136744 : CertTree := (.conflictDup 3 6 6 8)
theorem t136744_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,7,10,0,3] [] [] t136744 = true := by
  decide +kernel
def t136743 : CertTree := (.conflictDup 2 4 5 7)
theorem t136743_ok : checkTreeNode 11 72 11 [4,1,10,6,2,9,7,0,0,3] [] [] t136743 = true := by
  decide +kernel
def t136742 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t136742_ok : checkTreeNode 11 72 11 [4,1,0,6,2,9,7,0,0,3] [10] [] t136742 = true := by
  decide +kernel
def t97907 : CertTree := (.conflictDup 5 7 7 9)
theorem t97907_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,6,8,7,3] [] [] t97907 = true := by
  decide +kernel
def t97906 : CertTree := (.advance 8 10 t136817)
theorem t97906_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,6,8,7,3] [] [] t97906 = true := by
  dsimp only [t97906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136817_ok]
  decide +kernel
def t97905 : CertTree := (.conflictDup 1 3 8 10)
theorem t97905_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,6,8,7,3] [] [] t97905 = true := by
  decide +kernel
def t97904 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97904_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,6,8,7,3] [9] [] t97904 = true := by
  decide +kernel
def t97903 : CertTree := (.advance 8 10 t136816)
theorem t97903_ok : checkTreeNode 11 72 10 [4,1,8,0,2,0,6,0,7,3] [] [] t97903 = true := by
  dsimp only [t97903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136816_ok]
  decide +kernel
def t97902 : CertTree := (.conflictDup 4 6 8 10)
theorem t97902_ok : checkTreeNode 11 72 10 [4,1,0,0,2,9,6,7,8,3] [] [] t97902 = true := by
  decide +kernel
def t97901 : CertTree := (.conflictDup 3 5 8 10)
theorem t97901_ok : checkTreeNode 11 72 10 [4,1,0,9,2,0,6,7,8,3] [] [] t97901 = true := by
  decide +kernel
def t97900 : CertTree := (.advance 1 3 t136815)
theorem t97900_ok : checkTreeNode 11 72 10 [4,1,9,0,2,0,6,7,8,3] [] [] t97900 = true := by
  dsimp only [t97900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136815_ok]
  decide +kernel
def t97899 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t97899_ok : checkTreeNode 11 72 10 [4,1,0,0,2,0,6,7,8,3] [9] [] t97899 = true := by
  decide +kernel
def t97898 : CertTree := (.conflictDup 4 7 7 9)
theorem t97898_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,6,7,9,3] [] [] t97898 = true := by
  decide +kernel
def t97897 : CertTree := (.dual 10000 [(909,p 0x15292814938a498524a34618828c2),(455,p 0x5252)] [])
theorem t97897_ok : checkTreeNode 11 72 10 [4,1,0,9,2,8,6,7,0,3] [] [] t97897 = true := by
  decide +kernel
def t97896 : CertTree := (.conflictDup 0 3 5 7)
theorem t97896_ok : checkTreeNode 11 72 10 [4,1,9,0,2,8,6,7,0,3] [] [] t97896 = true := by
  decide +kernel
def t97895 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97895_ok : checkTreeNode 11 72 10 [4,1,0,0,2,8,6,7,0,3] [9] [] t97895 = true := by
  decide +kernel
def t97894 : CertTree := (.advance 3 5 t136814)
theorem t97894_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,6,7,9,3] [] [] t97894 = true := by
  dsimp only [t97894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136814_ok]
  decide +kernel
def t97893 : CertTree := (.advance 3 5 t136813)
theorem t97893_ok : checkTreeNode 11 72 10 [4,1,0,8,2,9,6,7,0,3] [] [] t97893 = true := by
  dsimp only [t97893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136813_ok]
  decide +kernel
def t97892 : CertTree := (.conflictDup 1 3 3 5)
theorem t97892_ok : checkTreeNode 11 72 10 [4,1,9,8,2,0,6,7,0,3] [] [] t97892 = true := by
  decide +kernel
def t97891 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97891_ok : checkTreeNode 11 72 10 [4,1,0,8,2,0,6,7,0,3] [9] [] t97891 = true := by
  decide +kernel
def t97890 : CertTree := (.branch false t136809 [(2,t136810),(3,t136811),(7,t136812)])
theorem t97890_ok : checkTreeNode 11 72 10 [4,1,0,0,2,7,6,0,8,3] [] [] t97890 = true := by
  dsimp only [t97890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136809_ok,t136810_ok,t136811_ok,t136812_ok]
  decide +kernel
def t97889 : CertTree := (.branch false t136805 [(2,t136806),(3,t136807),(8,t136808)])
theorem t97889_ok : checkTreeNode 11 72 10 [4,1,0,0,2,7,6,8,0,3] [] [] t97889 = true := by
  dsimp only [t97889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136805_ok,t136806_ok,t136807_ok,t136808_ok]
  decide +kernel
def t97888 : CertTree := (.branch false t136801 [(2,t136802),(5,t136803),(7,t136804)])
theorem t97888_ok : checkTreeNode 11 72 10 [4,1,0,7,2,0,6,0,8,3] [] [] t97888 = true := by
  dsimp only [t97888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136801_ok,t136802_ok,t136803_ok,t136804_ok]
  decide +kernel
def t97887 : CertTree := (.branch false t136797 [(2,t136798),(5,t136799),(8,t136800)])
theorem t97887_ok : checkTreeNode 11 72 10 [4,1,0,7,2,0,6,8,0,3] [] [] t97887 = true := by
  dsimp only [t97887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136797_ok,t136798_ok,t136799_ok,t136800_ok]
  decide +kernel
def t97886 : CertTree := (.conflictDup 0 3 8 10)
theorem t97886_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,6,0,9,3] [] [] t97886 = true := by
  decide +kernel
def t97885 : CertTree := (.branch false t136793 [(3,t136794),(5,t136795),(8,t136796)])
theorem t97885_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,6,9,0,3] [] [] t97885 = true := by
  dsimp only [t97885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136793_ok,t136794_ok,t136795_ok,t136796_ok]
  decide +kernel
def t97884 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t97884_ok : checkTreeNode 11 72 10 [4,1,7,0,2,9,6,0,0,3] [] [] t97884 = true := by
  decide +kernel
def t97883 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t97883_ok : checkTreeNode 11 72 10 [4,1,7,9,2,0,6,0,0,3] [] [] t97883 = true := by
  decide +kernel
def t97882 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t97882_ok : checkTreeNode 11 72 10 [4,1,7,0,2,0,6,0,0,3] [9] [] t97882 = true := by
  decide +kernel
def t97881 : CertTree := (.advance 8 10 t136792)
theorem t97881_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,0,9,7,3] [] [] t97881 = true := by
  dsimp only [t97881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136792_ok]
  decide +kernel
def t97880 : CertTree := (.advance 8 10 t136791)
theorem t97880_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,9,0,7,3] [] [] t97880 = true := by
  dsimp only [t97880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136791_ok]
  decide +kernel
def t97879 : CertTree := (.advance 8 10 t136790)
theorem t97879_ok : checkTreeNode 11 72 10 [4,1,0,9,2,6,0,0,7,3] [] [] t97879 = true := by
  dsimp only [t97879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136790_ok]
  decide +kernel
def t97878 : CertTree := (.conflictDup 1 3 8 10)
theorem t97878_ok : checkTreeNode 11 72 10 [4,1,9,0,2,6,0,0,7,3] [] [] t97878 = true := by
  decide +kernel
def t97877 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97877_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,0,0,7,3] [9] [] t97877 = true := by
  decide +kernel
def t97876 : CertTree := (.branch false t136786 [(2,t136787),(3,t136788),(6,t136789)])
theorem t97876_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,0,7,9,3] [] [] t97876 = true := by
  dsimp only [t97876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136786_ok,t136787_ok,t136788_ok,t136789_ok]
  decide +kernel
def t97875 : CertTree := (.branch false t136782 [(2,t136783),(3,t136784),(8,t136785)])
theorem t97875_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,9,7,0,3] [] [] t97875 = true := by
  dsimp only [t97875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136782_ok,t136783_ok,t136784_ok,t136785_ok]
  decide +kernel
def t97874 : CertTree := (.branch false t136778 [(2,t136779),(6,t136780),(8,t136781)])
theorem t97874_ok : checkTreeNode 11 72 10 [4,1,0,9,2,6,0,7,0,3] [] [] t97874 = true := by
  dsimp only [t97874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136778_ok,t136779_ok,t136780_ok,t136781_ok]
  decide +kernel
def t97873 : CertTree := (.advance 1 3 t136777)
theorem t97873_ok : checkTreeNode 11 72 10 [4,1,9,0,2,6,0,7,0,3] [] [] t97873 = true := by
  dsimp only [t97873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136777_ok]
  decide +kernel
def t97872 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t97872_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,0,7,0,3] [9] [] t97872 = true := by
  decide +kernel
def t97871 : CertTree := (.branch false t136773 [(2,t136774),(3,t136775),(7,t136776)])
theorem t97871_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,7,0,9,3] [] [] t97871 = true := by
  dsimp only [t97871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136773_ok,t136774_ok,t136775_ok,t136776_ok]
  decide +kernel
def t97870 : CertTree := (.branch false t136769 [(2,t136770),(3,t136771),(8,t136772)])
theorem t97870_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,7,9,0,3] [] [] t97870 = true := by
  dsimp only [t97870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136769_ok,t136770_ok,t136771_ok,t136772_ok]
  decide +kernel
def t97869 : CertTree := (.dual 16 [(1,p 0x555290714830a41442083c718830c2),(1,p 0x1521080e18c4),(2,p 0x2a4210)] [])
theorem t97869_ok : checkTreeNode 11 72 10 [4,1,0,9,2,6,7,0,0,3] [] [] t97869 = true := by
  decide +kernel
def t97868 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t97868_ok : checkTreeNode 11 72 10 [4,1,9,0,2,6,7,0,0,3] [] [] t97868 = true := by
  decide +kernel
def t97867 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t97867_ok : checkTreeNode 11 72 10 [4,1,0,0,2,6,7,0,0,3] [9] [] t97867 = true := by
  decide +kernel
def t97866 : CertTree := (.advance 8 10 t136768)
theorem t97866_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,0,9,7,3] [] [] t97866 = true := by
  dsimp only [t97866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136768_ok]
  decide +kernel
def t97865 : CertTree := (.advance 8 10 t136767)
theorem t97865_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,9,0,7,3] [] [] t97865 = true := by
  dsimp only [t97865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136767_ok]
  decide +kernel
def t97864 : CertTree := (.advance 8 10 t136766)
theorem t97864_ok : checkTreeNode 11 72 10 [4,1,0,6,2,9,0,0,7,3] [] [] t97864 = true := by
  dsimp only [t97864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136766_ok]
  decide +kernel
def t97863 : CertTree := (.conflictDup 1 3 8 10)
theorem t97863_ok : checkTreeNode 11 72 10 [4,1,9,6,2,0,0,0,7,3] [] [] t97863 = true := by
  decide +kernel
def t97862 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t97862_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,0,0,7,3] [9] [] t97862 = true := by
  decide +kernel
def t97861 : CertTree := (.branch false t136762 [(2,t136763),(5,t136764),(6,t136765)])
theorem t97861_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,0,7,9,3] [] [] t97861 = true := by
  dsimp only [t97861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136762_ok,t136763_ok,t136764_ok,t136765_ok]
  decide +kernel
def t97860 : CertTree := (.branch false t136758 [(2,t136759),(5,t136760),(8,t136761)])
theorem t97860_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,9,7,0,3] [] [] t97860 = true := by
  dsimp only [t97860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136758_ok,t136759_ok,t136760_ok,t136761_ok]
  decide +kernel
def t97859 : CertTree := (.branch false t136754 [(2,t136755),(6,t136756),(8,t136757)])
theorem t97859_ok : checkTreeNode 11 72 10 [4,1,0,6,2,9,0,7,0,3] [] [] t97859 = true := by
  dsimp only [t97859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136754_ok,t136755_ok,t136756_ok,t136757_ok]
  decide +kernel
def t97858 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t97858_ok : checkTreeNode 11 72 10 [4,1,9,6,2,0,0,7,0,3] [] [] t97858 = true := by
  decide +kernel
def t97857 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t97857_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,0,7,0,3] [9] [] t97857 = true := by
  decide +kernel
def t97856 : CertTree := (.branch false t136750 [(2,t136751),(5,t136752),(7,t136753)])
theorem t97856_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,7,0,9,3] [] [] t97856 = true := by
  dsimp only [t97856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136750_ok,t136751_ok,t136752_ok,t136753_ok]
  decide +kernel
def t97855 : CertTree := (.branch false t136746 [(2,t136747),(5,t136748),(8,t136749)])
theorem t97855_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,7,9,0,3] [] [] t97855 = true := by
  dsimp only [t97855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136746_ok,t136747_ok,t136748_ok,t136749_ok]
  decide +kernel
def t97854 : CertTree := (.branch false t136742 [(2,t136743),(7,t136744),(8,t136745)])
theorem t97854_ok : checkTreeNode 11 72 10 [4,1,0,6,2,9,7,0,0,3] [] [] t97854 = true := by
  dsimp only [t97854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136742_ok,t136743_ok,t136744_ok,t136745_ok]
  decide +kernel
def t97853 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t97853_ok : checkTreeNode 11 72 10 [4,1,9,6,2,0,7,0,0,3] [] [] t97853 = true := by
  decide +kernel
def t97852 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t97852_ok : checkTreeNode 11 72 10 [4,1,0,6,2,0,7,0,0,3] [9] [] t97852 = true := by
  decide +kernel
def t60054 : CertTree := (.branch false t97904 [(2,t97905),(3,t97906),(5,t97907)])
theorem t60054_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,6,8,7,3] [] [] t60054 = true := by
  dsimp only [t60054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97904_ok,t97905_ok,t97906_ok,t97907_ok]
  decide +kernel
def t60053 : CertTree := (.conflictDup 4 6 8 10)
theorem t60053_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,6,0,7,3] [] [] t60053 = true := by
  decide +kernel
def t60052 : CertTree := (.conflictDup 3 5 8 10)
theorem t60052_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,6,0,7,3] [] [] t60052 = true := by
  decide +kernel
def t60051 : CertTree := (.advance 1 3 t97903)
theorem t60051_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,6,0,7,3] [] [] t60051 = true := by
  dsimp only [t60051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97903_ok]
  decide +kernel
def t60050 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t60050_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,6,0,7,3] [8] [] t60050 = true := by
  decide +kernel
def t60049 : CertTree := (.branch false t97899 [(2,t97900),(3,t97901),(5,t97902)])
theorem t60049_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,6,7,8,3] [] [] t60049 = true := by
  dsimp only [t60049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97899_ok,t97900_ok,t97901_ok,t97902_ok]
  decide +kernel
def t60048 : CertTree := (.branch false t97895 [(2,t97896),(3,t97897),(8,t97898)])
theorem t60048_ok : checkTreeNode 11 72 9 [4,1,0,0,2,8,6,7,0,3] [] [] t60048 = true := by
  dsimp only [t60048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97895_ok,t97896_ok,t97897_ok,t97898_ok]
  decide +kernel
def t60047 : CertTree := (.branch false t97891 [(2,t97892),(5,t97893),(8,t97894)])
theorem t60047_ok : checkTreeNode 11 72 9 [4,1,0,8,2,0,6,7,0,3] [] [] t60047 = true := by
  dsimp only [t60047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97891_ok,t97892_ok,t97893_ok,t97894_ok]
  decide +kernel
def t60046 : CertTree := (.conflictDup 0 3 6 8)
theorem t60046_ok : checkTreeNode 11 72 9 [4,1,8,0,2,0,6,7,0,3] [] [] t60046 = true := by
  decide +kernel
def t60045 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t60045_ok : checkTreeNode 11 72 9 [4,1,0,0,2,0,6,7,0,3] [8] [] t60045 = true := by
  decide +kernel
def t60044 : CertTree := (.advance 4 6 t97890)
theorem t60044_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,6,0,8,3] [] [] t60044 = true := by
  dsimp only [t60044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97890_ok]
  decide +kernel
def t60043 : CertTree := (.advance 4 6 t97889)
theorem t60043_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,6,8,0,3] [] [] t60043 = true := by
  dsimp only [t60043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97889_ok]
  decide +kernel
def t60042 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60042_ok : checkTreeNode 11 72 9 [4,1,0,8,2,7,6,0,0,3] [] [] t60042 = true := by
  decide +kernel
def t60041 : CertTree := (.conflictDup 0 3 5 7)
theorem t60041_ok : checkTreeNode 11 72 9 [4,1,8,0,2,7,6,0,0,3] [] [] t60041 = true := by
  decide +kernel
def t60040 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t60040_ok : checkTreeNode 11 72 9 [4,1,0,0,2,7,6,0,0,3] [8] [] t60040 = true := by
  decide +kernel
def t60039 : CertTree := (.advance 3 5 t97888)
theorem t60039_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,6,0,8,3] [] [] t60039 = true := by
  dsimp only [t60039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97888_ok]
  decide +kernel
def t60038 : CertTree := (.advance 3 5 t97887)
theorem t60038_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,6,8,0,3] [] [] t60038 = true := by
  dsimp only [t60038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97887_ok]
  decide +kernel
def t60037 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210),(2142,p 0x4a52)] [])
theorem t60037_ok : checkTreeNode 11 72 9 [4,1,0,7,2,8,6,0,0,3] [] [] t60037 = true := by
  decide +kernel
def t60036 : CertTree := (.conflictDup 1 3 3 5)
theorem t60036_ok : checkTreeNode 11 72 9 [4,1,8,7,2,0,6,0,0,3] [] [] t60036 = true := by
  decide +kernel
def t60035 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t60035_ok : checkTreeNode 11 72 9 [4,1,0,7,2,0,6,0,0,3] [8] [] t60035 = true := by
  decide +kernel
def t60034 : CertTree := (.branch false t97882 [(3,t97883),(5,t97884),(7,t97885),(8,t97886)])
theorem t60034_ok : checkTreeNode 11 72 9 [4,1,7,0,2,0,6,0,0,3] [] [] t60034 = true := by
  dsimp only [t60034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97882_ok,t97883_ok,t97884_ok,t97885_ok,t97886_ok]
  decide +kernel
def t60033 : CertTree := (.branch false t97877 [(2,t97878),(3,t97879),(6,t97880),(7,t97881)])
theorem t60033_ok : checkTreeNode 11 72 9 [4,1,0,0,2,6,0,0,7,3] [] [] t60033 = true := by
  dsimp only [t60033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97877_ok,t97878_ok,t97879_ok,t97880_ok,t97881_ok]
  decide +kernel
def t60032 : CertTree := (.branch false t97872 [(2,t97873),(3,t97874),(6,t97875),(8,t97876)])
theorem t60032_ok : checkTreeNode 11 72 9 [4,1,0,0,2,6,0,7,0,3] [] [] t60032 = true := by
  dsimp only [t60032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97872_ok,t97873_ok,t97874_ok,t97875_ok,t97876_ok]
  decide +kernel
def t60031 : CertTree := (.branch false t97867 [(2,t97868),(3,t97869),(7,t97870),(8,t97871)])
theorem t60031_ok : checkTreeNode 11 72 9 [4,1,0,0,2,6,7,0,0,3] [] [] t60031 = true := by
  dsimp only [t60031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97867_ok,t97868_ok,t97869_ok,t97870_ok,t97871_ok]
  decide +kernel
def t60030 : CertTree := (.branch false t97862 [(2,t97863),(5,t97864),(6,t97865),(7,t97866)])
theorem t60030_ok : checkTreeNode 11 72 9 [4,1,0,6,2,0,0,0,7,3] [] [] t60030 = true := by
  dsimp only [t60030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97862_ok,t97863_ok,t97864_ok,t97865_ok,t97866_ok]
  decide +kernel
def t60029 : CertTree := (.branch false t97857 [(2,t97858),(5,t97859),(6,t97860),(8,t97861)])
theorem t60029_ok : checkTreeNode 11 72 9 [4,1,0,6,2,0,0,7,0,3] [] [] t60029 = true := by
  dsimp only [t60029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97857_ok,t97858_ok,t97859_ok,t97860_ok,t97861_ok]
  decide +kernel
def t60028 : CertTree := (.branch false t97852 [(2,t97853),(5,t97854),(7,t97855),(8,t97856)])
theorem t60028_ok : checkTreeNode 11 72 9 [4,1,0,6,2,0,7,0,0,3] [] [] t60028 = true := by
  dsimp only [t60028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97852_ok,t97853_ok,t97854_ok,t97855_ok,t97856_ok]
  decide +kernel
def t30578 : CertTree := (.branch false t60050 [(2,t60051),(3,t60052),(5,t60053),(7,t60054)])
theorem t30578_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,6,0,7,3] [] [] t30578 = true := by
  dsimp only [t30578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60050_ok,t60051_ok,t60052_ok,t60053_ok,t60054_ok]
  decide +kernel
def t30577 : CertTree := (.branch false t60045 [(2,t60046),(3,t60047),(5,t60048),(8,t60049)])
theorem t30577_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,6,7,0,3] [] [] t30577 = true := by
  dsimp only [t30577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60045_ok,t60046_ok,t60047_ok,t60048_ok,t60049_ok]
  decide +kernel
def t30576 : CertTree := (.branch false t60040 [(2,t60041),(3,t60042),(7,t60043),(8,t60044)])
theorem t30576_ok : checkTreeNode 11 72 8 [4,1,0,0,2,7,6,0,0,3] [] [] t30576 = true := by
  dsimp only [t30576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60040_ok,t60041_ok,t60042_ok,t60043_ok,t60044_ok]
  decide +kernel
def t30575 : CertTree := (.branch false t60035 [(2,t60036),(5,t60037),(7,t60038),(8,t60039)])
theorem t30575_ok : checkTreeNode 11 72 8 [4,1,0,7,2,0,6,0,0,3] [] [] t30575 = true := by
  dsimp only [t30575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60035_ok,t60036_ok,t60037_ok,t60038_ok,t60039_ok]
  decide +kernel
def t30574 : CertTree := (.advance 1 3 t60034)
theorem t30574_ok : checkTreeNode 11 72 8 [4,1,7,0,2,0,6,0,0,3] [] [] t30574 = true := by
  dsimp only [t30574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60034_ok]
  decide +kernel
def t30573 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t30573_ok : checkTreeNode 11 72 8 [4,1,0,0,2,0,6,0,0,3] [7] [] t30573 = true := by
  decide +kernel
def t30572 : CertTree := (.advance 4 6 t60033)
theorem t30572_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,0,0,7,3] [] [] t30572 = true := by
  dsimp only [t30572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60033_ok]
  decide +kernel
def t30571 : CertTree := (.advance 4 6 t60032)
theorem t30571_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,0,7,0,3] [] [] t30571 = true := by
  dsimp only [t30571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60032_ok]
  decide +kernel
def t30570 : CertTree := (.advance 4 6 t60031)
theorem t30570_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,7,0,0,3] [] [] t30570 = true := by
  dsimp only [t30570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60031_ok]
  decide +kernel
def t30569 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839439c834618830c2),(1389,p 0xaa239ce),(1111,p 0x9a239ce),(834,p 0x264210),(277,p 0x4a52)] [])
theorem t30569_ok : checkTreeNode 11 72 8 [4,1,0,7,2,6,0,0,0,3] [] [] t30569 = true := by
  decide +kernel
def t30568 : CertTree := (.conflictDup 1 3 4 6)
theorem t30568_ok : checkTreeNode 11 72 8 [4,1,7,0,2,6,0,0,0,3] [] [] t30568 = true := by
  decide +kernel
def t30567 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t30567_ok : checkTreeNode 11 72 8 [4,1,0,0,2,6,0,0,0,3] [7] [] t30567 = true := by
  decide +kernel
def t30566 : CertTree := (.advance 3 5 t60030)
theorem t30566_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,0,0,7,3] [] [] t30566 = true := by
  dsimp only [t30566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60030_ok]
  decide +kernel
def t30565 : CertTree := (.advance 3 5 t60029)
theorem t30565_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,0,7,0,3] [] [] t30565 = true := by
  dsimp only [t30565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60029_ok]
  decide +kernel
def t30564 : CertTree := (.advance 3 5 t60028)
theorem t30564_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,7,0,0,3] [] [] t30564 = true := by
  dsimp only [t30564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60028_ok]
  decide +kernel
def t30563 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839439c834618830c2),(1389,p 0xaa239ce),(1111,p 0x9a239ce),(834,p 0x264210),(277,p 0x4a52)] [])
theorem t30563_ok : checkTreeNode 11 72 8 [4,1,0,6,2,7,0,0,0,3] [] [] t30563 = true := by
  decide +kernel
def t30562 : CertTree := (.conflictDup 1 3 3 5)
theorem t30562_ok : checkTreeNode 11 72 8 [4,1,7,6,2,0,0,0,0,3] [] [] t30562 = true := by
  decide +kernel
def t30561 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t30561_ok : checkTreeNode 11 72 8 [4,1,0,6,2,0,0,0,0,3] [7] [] t30561 = true := by
  decide +kernel
def t12669 : CertTree := (.branch false t30573 [(2,t30574),(3,t30575),(5,t30576),(7,t30577),(8,t30578)])
theorem t12669_ok : checkTreeNode 11 72 7 [4,1,0,0,2,0,6,0,0,3] [] [] t12669 = true := by
  dsimp only [t12669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30573_ok,t30574_ok,t30575_ok,t30576_ok,t30577_ok,t30578_ok]
  decide +kernel
def t12668 : CertTree := (.branch false t30567 [(2,t30568),(3,t30569),(6,t30570),(7,t30571),(8,t30572)])
theorem t12668_ok : checkTreeNode 11 72 7 [4,1,0,0,2,6,0,0,0,3] [] [] t12668 = true := by
  dsimp only [t12668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30567_ok,t30568_ok,t30569_ok,t30570_ok,t30571_ok,t30572_ok]
  decide +kernel
def t12667 : CertTree := (.branch false t30561 [(2,t30562),(5,t30563),(6,t30564),(7,t30565),(8,t30566)])
theorem t12667_ok : checkTreeNode 11 72 7 [4,1,0,6,2,0,0,0,0,3] [] [] t12667 = true := by
  dsimp only [t12667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30561_ok,t30562_ok,t30563_ok,t30564_ok,t30565_ok,t30566_ok]
  decide +kernel
end Pure11L72
