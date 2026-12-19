import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203731 : CertTree := (.conflictDup 3 6 8 11)
theorem t203731_ok : checkTreeNode 12 85 15 [1,9,13,8,4,7,0,6,14,2,3] [] [] t203731 = true := by
  decide +kernel
def t203730 : CertTree := (.conflictDup 2 4 5 7)
theorem t203730_ok : checkTreeNode 12 85 15 [1,9,13,8,4,7,14,6,0,2,3] [] [] t203730 = true := by
  decide +kernel
def t203729 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203729_ok : checkTreeNode 12 85 15 [1,9,13,8,4,7,0,6,0,2,3] [14] [] t203729 = true := by
  decide +kernel
def t203728 : CertTree := (.conflictDup 3 6 8 11)
theorem t203728_ok : checkTreeNode 12 85 15 [1,9,13,7,4,8,0,6,14,2,3] [] [] t203728 = true := by
  decide +kernel
def t203727 : CertTree := (.conflictDup 2 4 6 8)
theorem t203727_ok : checkTreeNode 12 85 15 [1,9,13,7,4,8,14,6,0,2,3] [] [] t203727 = true := by
  decide +kernel
def t203726 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203726_ok : checkTreeNode 12 85 15 [1,9,13,7,4,8,0,6,0,2,3] [14] [] t203726 = true := by
  decide +kernel
def t191434 : CertTree := (.conflictDup 5 7 8 10)
theorem t191434_ok : checkTreeNode 12 85 14 [1,9,0,12,4,7,8,6,13,2,3] [] [] t191434 = true := by
  decide +kernel
def t191433 : CertTree := (.conflictDup 2 4 4 8)
theorem t191433_ok : checkTreeNode 12 85 14 [1,9,13,12,4,7,8,6,0,2,3] [] [] t191433 = true := by
  decide +kernel
def t191432 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191432_ok : checkTreeNode 12 85 14 [1,9,0,12,4,7,8,6,0,2,3] [13] [] t191432 = true := by
  decide +kernel
def t191431 : CertTree := (.conflictDup 3 6 7 9)
theorem t191431_ok : checkTreeNode 12 85 14 [1,9,0,8,4,7,0,6,13,2,3] [] [] t191431 = true := by
  decide +kernel
def t191430 : CertTree := (.conflictDup 3 6 6 8)
theorem t191430_ok : checkTreeNode 12 85 14 [1,9,0,8,4,7,13,6,0,2,3] [] [] t191430 = true := by
  decide +kernel
def t191429 : CertTree := (.branch false t203729 [(6,t203730),(8,t203731)])
theorem t191429_ok : checkTreeNode 12 85 14 [1,9,13,8,4,7,0,6,0,2,3] [] [] t191429 = true := by
  dsimp only [t191429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203729_ok,t203730_ok,t203731_ok]
  decide +kernel
def t191428 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191428_ok : checkTreeNode 12 85 14 [1,9,0,8,4,7,0,6,0,2,3] [13] [] t191428 = true := by
  decide +kernel
def t191427 : CertTree := (.conflictDup 0 3 8 11)
theorem t191427_ok : checkTreeNode 12 85 14 [1,9,8,12,4,7,0,6,13,2,3] [] [] t191427 = true := by
  decide +kernel
def t191426 : CertTree := (.conflictDup 2 4 5 7)
theorem t191426_ok : checkTreeNode 12 85 14 [1,9,8,12,4,7,13,6,0,2,3] [] [] t191426 = true := by
  decide +kernel
def t191425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191425_ok : checkTreeNode 12 85 14 [1,9,8,12,4,7,0,6,0,2,3] [13] [] t191425 = true := by
  decide +kernel
def t191424 : CertTree := (.conflictDup 6 8 8 11)
theorem t191424_ok : checkTreeNode 12 85 14 [1,8,0,10,4,7,12,6,13,2,3] [] [] t191424 = true := by
  decide +kernel
def t191423 : CertTree := (.conflictDup 2 4 4 7)
theorem t191423_ok : checkTreeNode 12 85 14 [1,8,13,10,4,7,12,6,0,2,3] [] [] t191423 = true := by
  decide +kernel
def t191422 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191422_ok : checkTreeNode 12 85 14 [1,8,0,10,4,7,12,6,0,2,3] [13] [] t191422 = true := by
  decide +kernel
def t191421 : CertTree := (.conflictDup 1 3 8 11)
theorem t191421_ok : checkTreeNode 12 85 14 [1,8,10,12,4,7,0,6,13,2,3] [] [] t191421 = true := by
  decide +kernel
def t191420 : CertTree := (.conflictDup 0 3 6 8)
theorem t191420_ok : checkTreeNode 12 85 14 [1,8,10,12,4,7,13,6,0,2,3] [] [] t191420 = true := by
  decide +kernel
def t191419 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t191419_ok : checkTreeNode 12 85 14 [1,8,10,12,4,7,0,6,0,2,3] [13] [] t191419 = true := by
  decide +kernel
def t191418 : CertTree := (.conflictDup 3 6 7 9)
theorem t191418_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,0,6,13,2,3] [] [] t191418 = true := by
  decide +kernel
def t191417 : CertTree := (.conflictDup 3 6 6 8)
theorem t191417_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,13,6,0,2,3] [] [] t191417 = true := by
  decide +kernel
def t191416 : CertTree := (.branch false t203726 [(6,t203727),(8,t203728)])
theorem t191416_ok : checkTreeNode 12 85 14 [1,9,13,7,4,8,0,6,0,2,3] [] [] t191416 = true := by
  dsimp only [t191416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203726_ok,t203727_ok,t203728_ok]
  decide +kernel
def t191415 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t191415_ok : checkTreeNode 12 85 14 [1,9,0,7,4,8,0,6,0,2,3] [13] [] t191415 = true := by
  decide +kernel
def t191414 : CertTree := (.conflictDup 4 6 8 11)
theorem t191414_ok : checkTreeNode 12 85 14 [1,8,0,7,4,13,10,6,12,2,3] [] [] t191414 = true := by
  decide +kernel
def t191413 : CertTree := (.conflictDup 2 4 7 10)
theorem t191413_ok : checkTreeNode 12 85 14 [1,8,13,7,4,0,10,6,12,2,3] [] [] t191413 = true := by
  decide +kernel
def t191412 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t191412_ok : checkTreeNode 12 85 14 [1,8,0,7,4,0,10,6,12,2,3] [13] [] t191412 = true := by
  decide +kernel
def t191411 : CertTree := (.conflictDup 0 3 7 10)
theorem t191411_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,10,6,13,2,3] [] [] t191411 = true := by
  decide +kernel
def t191410 : CertTree := (.conflictDup 2 5 5 7)
theorem t191410_ok : checkTreeNode 12 85 14 [1,8,12,7,4,13,10,6,0,2,3] [] [] t191410 = true := by
  decide +kernel
def t191409 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191409_ok : checkTreeNode 12 85 14 [1,8,12,7,4,0,10,6,0,2,3] [13] [] t191409 = true := by
  decide +kernel
def t191408 : CertTree := (.conflictDup 6 8 8 11)
theorem t191408_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,12,6,13,2,3] [] [] t191408 = true := by
  decide +kernel
def t191407 : CertTree := (.conflictDup 1 4 5 8)
theorem t191407_ok : checkTreeNode 12 85 14 [1,8,13,7,4,10,12,6,0,2,3] [] [] t191407 = true := by
  decide +kernel
def t191406 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191406_ok : checkTreeNode 12 85 14 [1,8,0,7,4,10,12,6,0,2,3] [13] [] t191406 = true := by
  decide +kernel
def t166955 : CertTree := (.conflictDup 1 3 8 11)
theorem t166955_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,7,6,12,2,3] [] [] t166955 = true := by
  decide +kernel
def t166954 : CertTree := (.conflictDup 2 4 5 7)
theorem t166954_ok : checkTreeNode 12 85 13 [1,9,8,11,4,12,7,6,0,2,3] [] [] t166954 = true := by
  decide +kernel
def t166953 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166953_ok : checkTreeNode 12 85 13 [1,9,8,11,4,0,7,6,0,2,3] [12] [] t166953 = true := by
  decide +kernel
def t166952 : CertTree := (.conflictDup 5 7 8 11)
theorem t166952_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,7,6,12,2,3] [] [] t166952 = true := by
  decide +kernel
def t166951 : CertTree := (.conflictDup 2 4 5 8)
theorem t166951_ok : checkTreeNode 12 85 13 [1,8,12,11,4,10,7,6,0,2,3] [] [] t166951 = true := by
  decide +kernel
def t166950 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166950_ok : checkTreeNode 12 85 13 [1,8,0,11,4,10,7,6,0,2,3] [12] [] t166950 = true := by
  decide +kernel
def t166949 : CertTree := (.conflictDup 5 7 8 11)
theorem t166949_ok : checkTreeNode 12 85 13 [1,8,11,0,4,10,7,6,12,2,3] [] [] t166949 = true := by
  decide +kernel
def t166948 : CertTree := (.conflictDup 2 4 5 8)
theorem t166948_ok : checkTreeNode 12 85 13 [1,8,11,12,4,10,7,6,0,2,3] [] [] t166948 = true := by
  decide +kernel
def t166947 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166947_ok : checkTreeNode 12 85 13 [1,8,11,0,4,10,7,6,0,2,3] [12] [] t166947 = true := by
  decide +kernel
def t166946 : CertTree := (.conflictDup 3 5 8 10)
theorem t166946_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,7,6,12,2,3] [] [] t166946 = true := by
  decide +kernel
def t166945 : CertTree := (.conflictDup 2 4 4 7)
theorem t166945_ok : checkTreeNode 12 85 13 [1,8,12,10,4,11,7,6,0,2,3] [] [] t166945 = true := by
  decide +kernel
def t166944 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t166944_ok : checkTreeNode 12 85 13 [1,8,0,10,4,11,7,6,0,2,3] [12] [] t166944 = true := by
  decide +kernel
def t166943 : CertTree := (.conflictDup 3 5 8 10)
theorem t166943_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,7,6,12,2,3] [] [] t166943 = true := by
  decide +kernel
def t166942 : CertTree := (.conflictDup 2 5 5 8)
theorem t166942_ok : checkTreeNode 12 85 13 [1,8,11,10,4,12,7,6,0,2,3] [] [] t166942 = true := by
  decide +kernel
def t166941 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166941_ok : checkTreeNode 12 85 13 [1,8,11,10,4,0,7,6,0,2,3] [12] [] t166941 = true := by
  decide +kernel
def t166940 : CertTree := (.conflictDup 1 3 7 9)
theorem t166940_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,7,6,12,2,3] [] [] t166940 = true := by
  decide +kernel
def t166939 : CertTree := (.conflictDup 2 5 5 8)
theorem t166939_ok : checkTreeNode 12 85 13 [1,8,10,11,4,12,7,6,0,2,3] [] [] t166939 = true := by
  decide +kernel
def t166938 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166938_ok : checkTreeNode 12 85 13 [1,8,10,11,4,0,7,6,0,2,3] [12] [] t166938 = true := by
  decide +kernel
def t166937 : CertTree := (.conflictDup 6 8 8 10)
theorem t166937_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,8,6,12,2,3] [] [] t166937 = true := by
  decide +kernel
def t166936 : CertTree := (.branch false t191432 [(2,t191433),(8,t191434)])
theorem t166936_ok : checkTreeNode 12 85 13 [1,9,0,12,4,7,8,6,0,2,3] [] [] t166936 = true := by
  dsimp only [t166936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191432_ok,t191433_ok,t191434_ok]
  decide +kernel
def t166935 : CertTree := (.conflictDup 1 3 5 8)
theorem t166935_ok : checkTreeNode 12 85 13 [1,9,12,0,4,7,8,6,0,2,3] [] [] t166935 = true := by
  decide +kernel
def t166934 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166934_ok : checkTreeNode 12 85 13 [1,9,0,0,4,7,8,6,0,2,3] [12] [] t166934 = true := by
  decide +kernel
def t166933 : CertTree := (.branch false t191428 [(2,t191429),(6,t191430),(8,t191431)])
theorem t166933_ok : checkTreeNode 12 85 13 [1,9,0,8,4,7,0,6,0,2,3] [] [] t166933 = true := by
  dsimp only [t166933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191428_ok,t191429_ok,t191430_ok,t191431_ok]
  decide +kernel
def t166932 : CertTree := (.conflictDup 1 3 8 11)
theorem t166932_ok : checkTreeNode 12 85 13 [1,9,8,0,4,7,0,6,12,2,3] [] [] t166932 = true := by
  decide +kernel
def t166931 : CertTree := (.conflictDup 0 3 6 8)
theorem t166931_ok : checkTreeNode 12 85 13 [1,9,8,0,4,7,12,6,0,2,3] [] [] t166931 = true := by
  decide +kernel
def t166930 : CertTree := (.branch false t191425 [(6,t191426),(8,t191427)])
theorem t166930_ok : checkTreeNode 12 85 13 [1,9,8,12,4,7,0,6,0,2,3] [] [] t166930 = true := by
  dsimp only [t166930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191425_ok,t191426_ok,t191427_ok]
  decide +kernel
def t166929 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166929_ok : checkTreeNode 12 85 13 [1,9,8,0,4,7,0,6,0,2,3] [12] [] t166929 = true := by
  decide +kernel
def t166928 : CertTree := (.conflictDup 5 7 8 11)
theorem t166928_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,10,6,12,2,3] [] [] t166928 = true := by
  decide +kernel
def t166927 : CertTree := (.conflictDup 3 5 6 8)
theorem t166927_ok : checkTreeNode 12 85 13 [1,8,0,12,4,7,10,6,0,2,3] [] [] t166927 = true := by
  decide +kernel
def t166926 : CertTree := (.conflictDup 0 3 4 7)
theorem t166926_ok : checkTreeNode 12 85 13 [1,8,12,0,4,7,10,6,0,2,3] [] [] t166926 = true := by
  decide +kernel
def t166925 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t166925_ok : checkTreeNode 12 85 13 [1,8,0,0,4,7,10,6,0,2,3] [12] [] t166925 = true := by
  decide +kernel
def t166924 : CertTree := (.conflictDup 3 5 8 10)
theorem t166924_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,0,6,12,2,3] [] [] t166924 = true := by
  decide +kernel
def t166923 : CertTree := (.branch false t191422 [(2,t191423),(8,t191424)])
theorem t166923_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,12,6,0,2,3] [] [] t166923 = true := by
  dsimp only [t166923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191422_ok,t191423_ok,t191424_ok]
  decide +kernel
def t166922 : CertTree := (.conflictDup 0 3 3 6)
theorem t166922_ok : checkTreeNode 12 85 13 [1,8,12,10,4,7,0,6,0,2,3] [] [] t166922 = true := by
  decide +kernel
def t166921 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166921_ok : checkTreeNode 12 85 13 [1,8,0,10,4,7,0,6,0,2,3] [12] [] t166921 = true := by
  decide +kernel
def t166920 : CertTree := (.conflictDup 1 3 7 9)
theorem t166920_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,0,6,12,2,3] [] [] t166920 = true := by
  decide +kernel
def t166919 : CertTree := (.conflictDup 1 3 6 8)
theorem t166919_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,12,6,0,2,3] [] [] t166919 = true := by
  decide +kernel
def t166918 : CertTree := (.branch false t191419 [(6,t191420),(8,t191421)])
theorem t166918_ok : checkTreeNode 12 85 13 [1,8,10,12,4,7,0,6,0,2,3] [] [] t166918 = true := by
  dsimp only [t166918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191419_ok,t191420_ok,t191421_ok]
  decide +kernel
def t166917 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t166917_ok : checkTreeNode 12 85 13 [1,8,10,0,4,7,0,6,0,2,3] [12] [] t166917 = true := by
  decide +kernel
def t166916 : CertTree := (.branch false t191415 [(2,t191416),(6,t191417),(8,t191418)])
theorem t166916_ok : checkTreeNode 12 85 13 [1,9,0,7,4,8,0,6,0,2,3] [] [] t166916 = true := by
  dsimp only [t166916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191415_ok,t191416_ok,t191417_ok,t191418_ok]
  decide +kernel
def t166915 : CertTree := (.branch false t191412 [(2,t191413),(5,t191414)])
theorem t166915_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,10,6,12,2,3] [] [] t166915 = true := by
  dsimp only [t166915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191412_ok,t191413_ok,t191414_ok]
  decide +kernel
def t166914 : CertTree := (.conflictDup 4 6 6 8)
theorem t166914_ok : checkTreeNode 12 85 13 [1,8,0,7,4,12,10,6,0,2,3] [] [] t166914 = true := by
  decide +kernel
def t166913 : CertTree := (.branch false t191409 [(5,t191410),(8,t191411)])
theorem t166913_ok : checkTreeNode 12 85 13 [1,8,12,7,4,0,10,6,0,2,3] [] [] t166913 = true := by
  dsimp only [t166913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191409_ok,t191410_ok,t191411_ok]
  decide +kernel
def t166912 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t166912_ok : checkTreeNode 12 85 13 [1,8,0,7,4,0,10,6,0,2,3] [12] [] t166912 = true := by
  decide +kernel
def t166911 : CertTree := (.conflictDup 4 6 8 10)
theorem t166911_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,0,6,12,2,3] [] [] t166911 = true := by
  decide +kernel
def t166910 : CertTree := (.branch false t191406 [(2,t191407),(8,t191408)])
theorem t166910_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,12,6,0,2,3] [] [] t166910 = true := by
  dsimp only [t166910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191406_ok,t191407_ok,t191408_ok]
  decide +kernel
def t166909 : CertTree := (.conflictDup 0 3 3 6)
theorem t166909_ok : checkTreeNode 12 85 13 [1,8,12,7,4,10,0,6,0,2,3] [] [] t166909 = true := by
  decide +kernel
def t166908 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t166908_ok : checkTreeNode 12 85 13 [1,8,0,7,4,10,0,6,0,2,3] [12] [] t166908 = true := by
  decide +kernel
def t166907 : CertTree := (.conflictDup 0 3 8 11)
theorem t166907_ok : checkTreeNode 12 85 13 [1,9,7,0,4,11,8,6,12,2,3] [] [] t166907 = true := by
  decide +kernel
def t166906 : CertTree := (.conflictDup 2 4 5 7)
theorem t166906_ok : checkTreeNode 12 85 13 [1,9,7,12,4,11,8,6,0,2,3] [] [] t166906 = true := by
  decide +kernel
def t166905 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166905_ok : checkTreeNode 12 85 13 [1,9,7,0,4,11,8,6,0,2,3] [12] [] t166905 = true := by
  decide +kernel
def t166904 : CertTree := (.conflictDup 0 3 8 11)
theorem t166904_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,8,6,12,2,3] [] [] t166904 = true := by
  decide +kernel
def t166903 : CertTree := (.conflictDup 1 3 4 6)
theorem t166903_ok : checkTreeNode 12 85 13 [1,9,7,11,4,12,8,6,0,2,3] [] [] t166903 = true := by
  decide +kernel
def t166902 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t166902_ok : checkTreeNode 12 85 13 [1,9,7,11,4,0,8,6,0,2,3] [12] [] t166902 = true := by
  decide +kernel
def t166901 : CertTree := (.conflictDup 6 8 8 11)
theorem t166901_ok : checkTreeNode 12 85 13 [1,8,7,0,4,10,11,6,12,2,3] [] [] t166901 = true := by
  decide +kernel
def t166900 : CertTree := (.conflictDup 1 4 5 8)
theorem t166900_ok : checkTreeNode 12 85 13 [1,8,7,12,4,10,11,6,0,2,3] [] [] t166900 = true := by
  decide +kernel
def t166899 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t166899_ok : checkTreeNode 12 85 13 [1,8,7,0,4,10,11,6,0,2,3] [12] [] t166899 = true := by
  decide +kernel
def t131048 : CertTree := (.conflictDup 6 8 8 10)
theorem t131048_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,7,6,11,2,3] [] [] t131048 = true := by
  decide +kernel
def t131047 : CertTree := (.conflictDup 3 5 5 7)
theorem t131047_ok : checkTreeNode 12 85 12 [1,9,0,11,4,8,7,6,0,2,3] [] [] t131047 = true := by
  decide +kernel
def t131046 : CertTree := (.conflictDup 0 3 5 8)
theorem t131046_ok : checkTreeNode 12 85 12 [1,9,11,0,4,8,7,6,0,2,3] [] [] t131046 = true := by
  decide +kernel
def t131045 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131045_ok : checkTreeNode 12 85 12 [1,9,0,0,4,8,7,6,0,2,3] [11] [] t131045 = true := by
  decide +kernel
def t131044 : CertTree := (.conflictDup 6 8 8 10)
theorem t131044_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,7,6,11,2,3] [] [] t131044 = true := by
  decide +kernel
def t131043 : CertTree := (.conflictDup 0 3 5 7)
theorem t131043_ok : checkTreeNode 12 85 12 [1,9,8,0,4,11,7,6,0,2,3] [] [] t131043 = true := by
  decide +kernel
def t131042 : CertTree := (.branch false t166953 [(5,t166954),(8,t166955)])
theorem t131042_ok : checkTreeNode 12 85 12 [1,9,8,11,4,0,7,6,0,2,3] [] [] t131042 = true := by
  dsimp only [t131042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166953_ok,t166954_ok,t166955_ok]
  decide +kernel
def t131041 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131041_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,7,6,0,2,3] [11] [] t131041 = true := by
  decide +kernel
def t131040 : CertTree := (.conflictDup 6 8 8 10)
theorem t131040_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,7,6,11,2,3] [] [] t131040 = true := by
  decide +kernel
def t131039 : CertTree := (.branch false t166950 [(2,t166951),(8,t166952)])
theorem t131039_ok : checkTreeNode 12 85 12 [1,8,0,11,4,10,7,6,0,2,3] [] [] t131039 = true := by
  dsimp only [t131039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166950_ok,t166951_ok,t166952_ok]
  decide +kernel
def t131038 : CertTree := (.branch false t166947 [(3,t166948),(8,t166949)])
theorem t131038_ok : checkTreeNode 12 85 12 [1,8,11,0,4,10,7,6,0,2,3] [] [] t131038 = true := by
  dsimp only [t131038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166947_ok,t166948_ok,t166949_ok]
  decide +kernel
def t131037 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t131037_ok : checkTreeNode 12 85 12 [1,8,0,0,4,10,7,6,0,2,3] [11] [] t131037 = true := by
  decide +kernel
def t131036 : CertTree := (.conflictDup 6 8 8 10)
theorem t131036_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,7,6,11,2,3] [] [] t131036 = true := by
  decide +kernel
def t131035 : CertTree := (.branch false t166944 [(2,t166945),(8,t166946)])
theorem t131035_ok : checkTreeNode 12 85 12 [1,8,0,10,4,11,7,6,0,2,3] [] [] t131035 = true := by
  dsimp only [t131035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166944_ok,t166945_ok,t166946_ok]
  decide +kernel
def t131034 : CertTree := (.branch false t166941 [(5,t166942),(8,t166943)])
theorem t131034_ok : checkTreeNode 12 85 12 [1,8,11,10,4,0,7,6,0,2,3] [] [] t131034 = true := by
  dsimp only [t131034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166941_ok,t166942_ok,t166943_ok]
  decide +kernel
def t131033 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t131033_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,7,6,0,2,3] [11] [] t131033 = true := by
  decide +kernel
def t131032 : CertTree := (.conflictDup 6 8 8 10)
theorem t131032_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,7,6,11,2,3] [] [] t131032 = true := by
  decide +kernel
def t131031 : CertTree := (.conflictDup 1 3 5 7)
theorem t131031_ok : checkTreeNode 12 85 12 [1,8,10,0,4,11,7,6,0,2,3] [] [] t131031 = true := by
  decide +kernel
def t131030 : CertTree := (.branch false t166938 [(5,t166939),(8,t166940)])
theorem t131030_ok : checkTreeNode 12 85 12 [1,8,10,11,4,0,7,6,0,2,3] [] [] t131030 = true := by
  dsimp only [t131030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166938_ok,t166939_ok,t166940_ok]
  decide +kernel
def t131029 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131029_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,7,6,0,2,3] [11] [] t131029 = true := by
  decide +kernel
def t131028 : CertTree := (.branch false t166934 [(2,t166935),(3,t166936),(8,t166937)])
theorem t131028_ok : checkTreeNode 12 85 12 [1,9,0,0,4,7,8,6,0,2,3] [] [] t131028 = true := by
  dsimp only [t131028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166934_ok,t166935_ok,t166936_ok,t166937_ok]
  decide +kernel
def t131027 : CertTree := (.advance 3 5 t166933)
theorem t131027_ok : checkTreeNode 12 85 12 [1,9,0,8,4,7,0,6,0,2,3] [] [] t131027 = true := by
  dsimp only [t131027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166933_ok]
  decide +kernel
def t131026 : CertTree := (.branch false t166929 [(3,t166930),(6,t166931),(8,t166932)])
theorem t131026_ok : checkTreeNode 12 85 12 [1,9,8,0,4,7,0,6,0,2,3] [] [] t131026 = true := by
  dsimp only [t131026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166929_ok,t166930_ok,t166931_ok,t166932_ok]
  decide +kernel
def t131025 : CertTree := (.branch false t166925 [(2,t166926),(3,t166927),(8,t166928)])
theorem t131025_ok : checkTreeNode 12 85 12 [1,8,0,0,4,7,10,6,0,2,3] [] [] t131025 = true := by
  dsimp only [t131025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166925_ok,t166926_ok,t166927_ok,t166928_ok]
  decide +kernel
def t131024 : CertTree := (.branch false t166921 [(2,t166922),(6,t166923),(8,t166924)])
theorem t131024_ok : checkTreeNode 12 85 12 [1,8,0,10,4,7,0,6,0,2,3] [] [] t131024 = true := by
  dsimp only [t131024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166921_ok,t166922_ok,t166923_ok,t166924_ok]
  decide +kernel
def t131023 : CertTree := (.branch false t166917 [(3,t166918),(6,t166919),(8,t166920)])
theorem t131023_ok : checkTreeNode 12 85 12 [1,8,10,0,4,7,0,6,0,2,3] [] [] t131023 = true := by
  dsimp only [t131023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166917_ok,t166918_ok,t166919_ok,t166920_ok]
  decide +kernel
def t131022 : CertTree := (.advance 4 6 t166916)
theorem t131022_ok : checkTreeNode 12 85 12 [1,9,0,7,4,8,0,6,0,2,3] [] [] t131022 = true := by
  dsimp only [t131022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166916_ok]
  decide +kernel
def t131021 : CertTree := (.branch false t166912 [(2,t166913),(5,t166914),(8,t166915)])
theorem t131021_ok : checkTreeNode 12 85 12 [1,8,0,7,4,0,10,6,0,2,3] [] [] t131021 = true := by
  dsimp only [t131021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166912_ok,t166913_ok,t166914_ok,t166915_ok]
  decide +kernel
def t131020 : CertTree := (.branch false t166908 [(2,t166909),(6,t166910),(8,t166911)])
theorem t131020_ok : checkTreeNode 12 85 12 [1,8,0,7,4,10,0,6,0,2,3] [] [] t131020 = true := by
  dsimp only [t131020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166908_ok,t166909_ok,t166910_ok,t166911_ok]
  decide +kernel
def t131019 : CertTree := (.conflictDup 1 3 8 11)
theorem t131019_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,8,6,11,2,3] [] [] t131019 = true := by
  decide +kernel
def t131018 : CertTree := (.branch false t166905 [(3,t166906),(8,t166907)])
theorem t131018_ok : checkTreeNode 12 85 12 [1,9,7,0,4,11,8,6,0,2,3] [] [] t131018 = true := by
  dsimp only [t131018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166905_ok,t166906_ok,t166907_ok]
  decide +kernel
def t131017 : CertTree := (.branch false t166902 [(5,t166903),(8,t166904)])
theorem t131017_ok : checkTreeNode 12 85 12 [1,9,7,11,4,0,8,6,0,2,3] [] [] t131017 = true := by
  dsimp only [t131017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166902_ok,t166903_ok,t166904_ok]
  decide +kernel
def t131016 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t131016_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,8,6,0,2,3] [11] [] t131016 = true := by
  decide +kernel
def t131015 : CertTree := (.conflictDup 1 3 8 11)
theorem t131015_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,0,6,11,2,3] [] [] t131015 = true := by
  decide +kernel
def t131014 : CertTree := (.conflictDup 0 3 6 8)
theorem t131014_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,11,6,0,2,3] [] [] t131014 = true := by
  decide +kernel
def t131013 : CertTree := (.dual 7 [(1,p 0x2e5a504c839841ca)] [])
theorem t131013_ok : checkTreeNode 12 85 12 [1,9,7,11,4,8,0,6,0,2,3] [] [] t131013 = true := by
  decide +kernel
def t131012 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131012_ok : checkTreeNode 12 85 12 [1,9,7,0,4,8,0,6,0,2,3] [11] [] t131012 = true := by
  decide +kernel
def t131011 : CertTree := (.conflictDup 0 3 8 11)
theorem t131011_ok : checkTreeNode 12 85 12 [1,8,7,0,4,10,0,6,11,2,3] [] [] t131011 = true := by
  decide +kernel
def t131010 : CertTree := (.branch false t166899 [(3,t166900),(8,t166901)])
theorem t131010_ok : checkTreeNode 12 85 12 [1,8,7,0,4,10,11,6,0,2,3] [] [] t131010 = true := by
  dsimp only [t131010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166899_ok,t166900_ok,t166901_ok]
  decide +kernel
def t131009 : CertTree := (.conflictDup 1 3 3 5)
theorem t131009_ok : checkTreeNode 12 85 12 [1,8,7,11,4,10,0,6,0,2,3] [] [] t131009 = true := by
  decide +kernel
def t131008 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t131008_ok : checkTreeNode 12 85 12 [1,8,7,0,4,10,0,6,0,2,3] [11] [] t131008 = true := by
  decide +kernel
def t131007 : CertTree := (.conflictDup 0 3 8 11)
theorem t131007_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,0,6,11,2,3] [] [] t131007 = true := by
  decide +kernel
def t131006 : CertTree := (.conflictDup 2 4 6 8)
theorem t131006_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,11,6,0,2,3] [] [] t131006 = true := by
  decide +kernel
def t131005 : CertTree := (.conflictDup 1 3 4 6)
theorem t131005_ok : checkTreeNode 12 85 12 [1,8,7,10,4,11,0,6,0,2,3] [] [] t131005 = true := by
  decide +kernel
def t131004 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t131004_ok : checkTreeNode 12 85 12 [1,8,7,10,4,0,0,6,0,2,3] [11] [] t131004 = true := by
  decide +kernel
def t93096 : CertTree := (.conflictDup 5 7 8 11)
theorem t93096_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,7,6,10,2,3] [] [] t93096 = true := by
  decide +kernel
def t93095 : CertTree := (.conflictDup 2 4 4 7)
theorem t93095_ok : checkTreeNode 12 85 11 [1,0,9,10,4,8,7,6,0,2,3] [] [] t93095 = true := by
  decide +kernel
def t93094 : CertTree := (.conflictDup 1 3 4 7)
theorem t93094_ok : checkTreeNode 12 85 11 [1,10,9,0,4,8,7,6,0,2,3] [] [] t93094 = true := by
  decide +kernel
def t93093 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93093_ok : checkTreeNode 12 85 11 [1,0,9,0,4,8,7,6,0,2,3] [10] [] t93093 = true := by
  decide +kernel
def t93092 : CertTree := (.branch false t131045 [(2,t131046),(3,t131047),(8,t131048)])
theorem t93092_ok : checkTreeNode 12 85 11 [1,9,0,0,4,8,7,6,0,2,3] [] [] t93092 = true := by
  dsimp only [t93092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131045_ok,t131046_ok,t131047_ok,t131048_ok]
  decide +kernel
def t93091 : CertTree := (.branch false t131041 [(3,t131042),(5,t131043),(8,t131044)])
theorem t93091_ok : checkTreeNode 12 85 11 [1,9,8,0,4,0,7,6,0,2,3] [] [] t93091 = true := by
  dsimp only [t93091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131041_ok,t131042_ok,t131043_ok,t131044_ok]
  decide +kernel
def t93090 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t93090_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,7,6,10,2,3] [] [] t93090 = true := by
  decide +kernel
def t93089 : CertTree := (.branch false t131037 [(2,t131038),(3,t131039),(8,t131040)])
theorem t93089_ok : checkTreeNode 12 85 11 [1,8,0,0,4,10,7,6,0,2,3] [] [] t93089 = true := by
  dsimp only [t93089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131037_ok,t131038_ok,t131039_ok,t131040_ok]
  decide +kernel
def t93088 : CertTree := (.branch false t131033 [(2,t131034),(5,t131035),(8,t131036)])
theorem t93088_ok : checkTreeNode 12 85 11 [1,8,0,10,4,0,7,6,0,2,3] [] [] t93088 = true := by
  dsimp only [t93088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131033_ok,t131034_ok,t131035_ok,t131036_ok]
  decide +kernel
def t93087 : CertTree := (.branch false t131029 [(3,t131030),(5,t131031),(8,t131032)])
theorem t93087_ok : checkTreeNode 12 85 11 [1,8,10,0,4,0,7,6,0,2,3] [] [] t93087 = true := by
  dsimp only [t93087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131029_ok,t131030_ok,t131031_ok,t131032_ok]
  decide +kernel
def t93086 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93086_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,7,6,0,2,3] [10] [] t93086 = true := by
  decide +kernel
def t93085 : CertTree := (.conflictDup 5 7 8 11)
theorem t93085_ok : checkTreeNode 12 85 11 [1,0,9,0,4,7,8,6,10,2,3] [] [] t93085 = true := by
  decide +kernel
def t93084 : CertTree := (.conflictDup 3 5 6 8)
theorem t93084_ok : checkTreeNode 12 85 11 [1,0,9,10,4,7,8,6,0,2,3] [] [] t93084 = true := by
  decide +kernel
def t93083 : CertTree := (.conflictDup 1 3 4 7)
theorem t93083_ok : checkTreeNode 12 85 11 [1,10,9,0,4,7,8,6,0,2,3] [] [] t93083 = true := by
  decide +kernel
def t93082 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93082_ok : checkTreeNode 12 85 11 [1,0,9,0,4,7,8,6,0,2,3] [10] [] t93082 = true := by
  decide +kernel
def t93081 : CertTree := (.advance 4 6 t131028)
theorem t93081_ok : checkTreeNode 12 85 11 [1,9,0,0,4,7,8,6,0,2,3] [] [] t93081 = true := by
  dsimp only [t93081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131028_ok]
  decide +kernel
def t93080 : CertTree := (.advance 4 6 t131027)
theorem t93080_ok : checkTreeNode 12 85 11 [1,9,0,8,4,7,0,6,0,2,3] [] [] t93080 = true := by
  dsimp only [t93080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131027_ok]
  decide +kernel
def t93079 : CertTree := (.conflictDup 6 8 8 11)
theorem t93079_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,9,6,10,2,3] [] [] t93079 = true := by
  decide +kernel
def t93078 : CertTree := (.conflictDup 2 5 5 8)
theorem t93078_ok : checkTreeNode 12 85 11 [1,0,8,10,4,7,9,6,0,2,3] [] [] t93078 = true := by
  decide +kernel
def t93077 : CertTree := (.conflictDup 0 2 4 6)
theorem t93077_ok : checkTreeNode 12 85 11 [1,10,8,0,4,7,9,6,0,2,3] [] [] t93077 = true := by
  decide +kernel
def t93076 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93076_ok : checkTreeNode 12 85 11 [1,0,8,0,4,7,9,6,0,2,3] [10] [] t93076 = true := by
  decide +kernel
def t93075 : CertTree := (.advance 4 6 t131026)
theorem t93075_ok : checkTreeNode 12 85 11 [1,9,8,0,4,7,0,6,0,2,3] [] [] t93075 = true := by
  dsimp only [t93075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131026_ok]
  decide +kernel
def t93074 : CertTree := (.dual 4 [(1,p 0x88e730b1c318818c2),(1,p 0x1ce71618c6)] [])
theorem t93074_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,0,6,10,2,3] [] [] t93074 = true := by
  decide +kernel
def t93073 : CertTree := (.advance 4 6 t131025)
theorem t93073_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,10,6,0,2,3] [] [] t93073 = true := by
  dsimp only [t93073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131025_ok]
  decide +kernel
def t93072 : CertTree := (.advance 4 6 t131024)
theorem t93072_ok : checkTreeNode 12 85 11 [1,8,0,10,4,7,0,6,0,2,3] [] [] t93072 = true := by
  dsimp only [t93072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131024_ok]
  decide +kernel
def t93071 : CertTree := (.advance 4 6 t131023)
theorem t93071_ok : checkTreeNode 12 85 11 [1,8,10,0,4,7,0,6,0,2,3] [] [] t93071 = true := by
  dsimp only [t93071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131023_ok]
  decide +kernel
def t93070 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93070_ok : checkTreeNode 12 85 11 [1,8,0,0,4,7,0,6,0,2,3] [10] [] t93070 = true := by
  decide +kernel
def t93069 : CertTree := (.advance 3 5 t131022)
theorem t93069_ok : checkTreeNode 12 85 11 [1,9,0,7,4,8,0,6,0,2,3] [] [] t93069 = true := by
  dsimp only [t93069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131022_ok]
  decide +kernel
def t93068 : CertTree := (.dual 10001 [(1667,p 0x89a318a24318818c2),(3333,p 0x1134631418c6)] [])
theorem t93068_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,0,6,10,2,3] [] [] t93068 = true := by
  decide +kernel
def t93067 : CertTree := (.advance 3 5 t131021)
theorem t93067_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,10,6,0,2,3] [] [] t93067 = true := by
  dsimp only [t93067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131021_ok]
  decide +kernel
def t93066 : CertTree := (.advance 3 5 t131020)
theorem t93066_ok : checkTreeNode 12 85 11 [1,8,0,7,4,10,0,6,0,2,3] [] [] t93066 = true := by
  dsimp only [t93066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131020_ok]
  decide +kernel
def t93065 : CertTree := (.dual 9999 [(667,p 0x172d282a89062873103186),(666,p 0xb9694134473143188)] [])
theorem t93065_ok : checkTreeNode 12 85 11 [1,8,10,7,4,0,0,6,0,2,3] [] [] t93065 = true := by
  decide +kernel
def t93064 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93064_ok : checkTreeNode 12 85 11 [1,8,0,7,4,0,0,6,0,2,3] [10] [] t93064 = true := by
  decide +kernel
def t93063 : CertTree := (.conflictDup 4 7 7 11)
theorem t93063_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,8,6,10,2,3] [] [] t93063 = true := by
  decide +kernel
def t93062 : CertTree := (.conflictDup 3 5 6 8)
theorem t93062_ok : checkTreeNode 12 85 11 [1,0,7,10,4,9,8,6,0,2,3] [] [] t93062 = true := by
  decide +kernel
def t93061 : CertTree := (.conflictDup 1 3 5 7)
theorem t93061_ok : checkTreeNode 12 85 11 [1,10,7,0,4,9,8,6,0,2,3] [] [] t93061 = true := by
  decide +kernel
def t93060 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93060_ok : checkTreeNode 12 85 11 [1,0,7,0,4,9,8,6,0,2,3] [10] [] t93060 = true := by
  decide +kernel
def t93059 : CertTree := (.branch false t131016 [(3,t131017),(5,t131018),(8,t131019)])
theorem t93059_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,8,6,0,2,3] [] [] t93059 = true := by
  dsimp only [t93059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131016_ok,t131017_ok,t131018_ok,t131019_ok]
  decide +kernel
def t93058 : CertTree := (.conflictDup 6 8 8 11)
theorem t93058_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,9,6,10,2,3] [] [] t93058 = true := by
  decide +kernel
def t93057 : CertTree := (.conflictDup 2 4 5 7)
theorem t93057_ok : checkTreeNode 12 85 11 [1,0,7,10,4,8,9,6,0,2,3] [] [] t93057 = true := by
  decide +kernel
def t93056 : CertTree := (.conflictDup 1 3 5 7)
theorem t93056_ok : checkTreeNode 12 85 11 [1,10,7,0,4,8,9,6,0,2,3] [] [] t93056 = true := by
  decide +kernel
def t93055 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t93055_ok : checkTreeNode 12 85 11 [1,0,7,0,4,8,9,6,0,2,3] [10] [] t93055 = true := by
  decide +kernel
def t93054 : CertTree := (.branch false t131012 [(3,t131013),(6,t131014),(8,t131015)])
theorem t93054_ok : checkTreeNode 12 85 11 [1,9,7,0,4,8,0,6,0,2,3] [] [] t93054 = true := by
  dsimp only [t93054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131012_ok,t131013_ok,t131014_ok,t131015_ok]
  decide +kernel
def t93053 : CertTree := (.conflictDup 1 3 8 11)
theorem t93053_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,0,6,10,2,3] [] [] t93053 = true := by
  decide +kernel
def t93052 : CertTree := (.conflictDup 0 3 6 8)
theorem t93052_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,10,6,0,2,3] [] [] t93052 = true := by
  decide +kernel
def t93051 : CertTree := (.branch false t131008 [(3,t131009),(6,t131010),(8,t131011)])
theorem t93051_ok : checkTreeNode 12 85 11 [1,8,7,0,4,10,0,6,0,2,3] [] [] t93051 = true := by
  dsimp only [t93051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131008_ok,t131009_ok,t131010_ok,t131011_ok]
  decide +kernel
def t93050 : CertTree := (.branch false t131004 [(5,t131005),(6,t131006),(8,t131007)])
theorem t93050_ok : checkTreeNode 12 85 11 [1,8,7,10,4,0,0,6,0,2,3] [] [] t93050 = true := by
  dsimp only [t93050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131004_ok,t131005_ok,t131006_ok,t131007_ok]
  decide +kernel
def t93049 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t93049_ok : checkTreeNode 12 85 11 [1,8,7,0,4,0,0,6,0,2,3] [10] [] t93049 = true := by
  decide +kernel
def t56488 : CertTree := (.conflictDup 5 7 7 9)
theorem t56488_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,7,6,9,2,3] [] [] t56488 = true := by
  decide +kernel
def t56487 : CertTree := (.conflictDup 3 5 6 8)
theorem t56487_ok : checkTreeNode 12 85 10 [1,0,0,9,4,8,7,6,0,2,3] [] [] t56487 = true := by
  decide +kernel
def t56486 : CertTree := (.branch false t93093 [(1,t93094),(3,t93095),(8,t93096)])
theorem t56486_ok : checkTreeNode 12 85 10 [1,0,9,0,4,8,7,6,0,2,3] [] [] t56486 = true := by
  dsimp only [t56486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93093_ok,t93094_ok,t93095_ok,t93096_ok]
  decide +kernel
def t56485 : CertTree := (.advance 0 2 t93092)
theorem t56485_ok : checkTreeNode 12 85 10 [1,9,0,0,4,8,7,6,0,2,3] [] [] t56485 = true := by
  dsimp only [t56485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93092_ok]
  decide +kernel
def t56484 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t56484_ok : checkTreeNode 12 85 10 [1,0,0,0,4,8,7,6,0,2,3] [9] [] t56484 = true := by
  decide +kernel
def t56483 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56483_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,7,6,9,2,3] [] [] t56483 = true := by
  decide +kernel
def t56482 : CertTree := (.conflictDup 4 6 6 8)
theorem t56482_ok : checkTreeNode 12 85 10 [1,0,8,0,4,9,7,6,0,2,3] [] [] t56482 = true := by
  decide +kernel
def t56481 : CertTree := (.conflictDup 3 5 6 8)
theorem t56481_ok : checkTreeNode 12 85 10 [1,0,8,9,4,0,7,6,0,2,3] [] [] t56481 = true := by
  decide +kernel
def t56480 : CertTree := (.advance 0 2 t93091)
theorem t56480_ok : checkTreeNode 12 85 10 [1,9,8,0,4,0,7,6,0,2,3] [] [] t56480 = true := by
  dsimp only [t56480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93091_ok]
  decide +kernel
def t56479 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56479_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,7,6,0,2,3] [9] [] t56479 = true := by
  decide +kernel
def t56478 : CertTree := (.branch false t93086 [(2,t93087),(3,t93088),(5,t93089),(8,t93090)])
theorem t56478_ok : checkTreeNode 12 85 10 [1,8,0,0,4,0,7,6,0,2,3] [] [] t56478 = true := by
  dsimp only [t56478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93086_ok,t93087_ok,t93088_ok,t93089_ok,t93090_ok]
  decide +kernel
def t56477 : CertTree := (.conflictDup 6 8 8 11)
theorem t56477_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,8,6,9,2,3] [] [] t56477 = true := by
  decide +kernel
def t56476 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56476_ok : checkTreeNode 12 85 10 [1,0,0,9,4,7,8,6,0,2,3] [] [] t56476 = true := by
  decide +kernel
def t56475 : CertTree := (.branch false t93082 [(1,t93083),(3,t93084),(8,t93085)])
theorem t56475_ok : checkTreeNode 12 85 10 [1,0,9,0,4,7,8,6,0,2,3] [] [] t56475 = true := by
  dsimp only [t56475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93082_ok,t93083_ok,t93084_ok,t93085_ok]
  decide +kernel
def t56474 : CertTree := (.advance 0 2 t93081)
theorem t56474_ok : checkTreeNode 12 85 10 [1,9,0,0,4,7,8,6,0,2,3] [] [] t56474 = true := by
  dsimp only [t56474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93081_ok]
  decide +kernel
def t56473 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25261e6962882),(1,p 0x2e5a5025271a5922082),(2,p 0x172d281a4922082),(3,p 0x2d291638e1882),(1,p 0x10840a1082)] [])
theorem t56473_ok : checkTreeNode 12 85 10 [1,0,0,0,4,7,8,6,0,2,3] [9] [] t56473 = true := by
  decide +kernel
def t56472 : CertTree := (.conflictDup 4 6 8 10)
theorem t56472_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,0,6,9,2,3] [] [] t56472 = true := by
  decide +kernel
def t56471 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56471_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,9,6,0,2,3] [] [] t56471 = true := by
  decide +kernel
def t56470 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56470_ok : checkTreeNode 12 85 10 [1,0,9,8,4,7,0,6,0,2,3] [] [] t56470 = true := by
  decide +kernel
def t56469 : CertTree := (.advance 0 2 t93080)
theorem t56469_ok : checkTreeNode 12 85 10 [1,9,0,8,4,7,0,6,0,2,3] [] [] t56469 = true := by
  dsimp only [t56469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93080_ok]
  decide +kernel
def t56468 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56468_ok : checkTreeNode 12 85 10 [1,0,0,8,4,7,0,6,0,2,3] [9] [] t56468 = true := by
  decide +kernel
def t56467 : CertTree := (.conflictDup 4 6 8 10)
theorem t56467_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,0,6,9,2,3] [] [] t56467 = true := by
  decide +kernel
def t56466 : CertTree := (.branch false t93076 [(1,t93077),(3,t93078),(8,t93079)])
theorem t56466_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,9,6,0,2,3] [] [] t56466 = true := by
  dsimp only [t56466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93076_ok,t93077_ok,t93078_ok,t93079_ok]
  decide +kernel
def t56465 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56465_ok : checkTreeNode 12 85 10 [1,0,8,9,4,7,0,6,0,2,3] [] [] t56465 = true := by
  decide +kernel
def t56464 : CertTree := (.advance 0 2 t93075)
theorem t56464_ok : checkTreeNode 12 85 10 [1,9,8,0,4,7,0,6,0,2,3] [] [] t56464 = true := by
  dsimp only [t56464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93075_ok]
  decide +kernel
def t56463 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56463_ok : checkTreeNode 12 85 10 [1,0,8,0,4,7,0,6,0,2,3] [9] [] t56463 = true := by
  decide +kernel
def t56462 : CertTree := (.branch false t93070 [(2,t93071),(3,t93072),(6,t93073),(8,t93074)])
theorem t56462_ok : checkTreeNode 12 85 10 [1,8,0,0,4,7,0,6,0,2,3] [] [] t56462 = true := by
  dsimp only [t56462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93070_ok,t93071_ok,t93072_ok,t93073_ok,t93074_ok]
  decide +kernel
def t56461 : CertTree := (.conflictDup 3 5 8 10)
theorem t56461_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,0,6,9,2,3] [] [] t56461 = true := by
  decide +kernel
def t56460 : CertTree := (.dual 10 [(1,p 0x172d281693894986962882)] [])
theorem t56460_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,9,6,0,2,3] [] [] t56460 = true := by
  decide +kernel
def t56459 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56459_ok : checkTreeNode 12 85 10 [1,0,9,7,4,8,0,6,0,2,3] [] [] t56459 = true := by
  decide +kernel
def t56458 : CertTree := (.advance 0 2 t93069)
theorem t56458_ok : checkTreeNode 12 85 10 [1,9,0,7,4,8,0,6,0,2,3] [] [] t56458 = true := by
  dsimp only [t56458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93069_ok]
  decide +kernel
def t56457 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t56457_ok : checkTreeNode 12 85 10 [1,0,0,7,4,8,0,6,0,2,3] [9] [] t56457 = true := by
  decide +kernel
def t56456 : CertTree := (.branch false t93064 [(2,t93065),(5,t93066),(6,t93067),(8,t93068)])
theorem t56456_ok : checkTreeNode 12 85 10 [1,8,0,7,4,0,0,6,0,2,3] [] [] t56456 = true := by
  dsimp only [t56456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93064_ok,t93065_ok,t93066_ok,t93067_ok,t93068_ok]
  decide +kernel
def t56455 : CertTree := (.conflictDup 6 8 8 11)
theorem t56455_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,8,6,9,2,3] [] [] t56455 = true := by
  decide +kernel
def t56454 : CertTree := (.branch false t93060 [(1,t93061),(3,t93062),(8,t93063)])
theorem t56454_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,8,6,0,2,3] [] [] t56454 = true := by
  dsimp only [t56454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93060_ok,t93061_ok,t93062_ok,t93063_ok]
  decide +kernel
def t56453 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t56453_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,8,6,0,2,3] [] [] t56453 = true := by
  decide +kernel
def t56452 : CertTree := (.advance 0 2 t93059)
theorem t56452_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,8,6,0,2,3] [] [] t56452 = true := by
  dsimp only [t56452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93059_ok]
  decide +kernel
def t56451 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t56451_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,8,6,0,2,3] [9] [] t56451 = true := by
  decide +kernel
def t56450 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t56450_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,0,6,9,2,3] [] [] t56450 = true := by
  decide +kernel
def t56449 : CertTree := (.branch false t93055 [(1,t93056),(3,t93057),(8,t93058)])
theorem t56449_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,9,6,0,2,3] [] [] t56449 = true := by
  dsimp only [t56449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93055_ok,t93056_ok,t93057_ok,t93058_ok]
  decide +kernel
def t56448 : CertTree := (.dual 10002 [(294,p 0x5cb4a0b92730839441c820e31a3082),(1177,p 0x172d282241cc1ce5122082)] [])
theorem t56448_ok : checkTreeNode 12 85 10 [1,0,7,9,4,8,0,6,0,2,3] [] [] t56448 = true := by
  decide +kernel
def t56447 : CertTree := (.advance 0 2 t93054)
theorem t56447_ok : checkTreeNode 12 85 10 [1,9,7,0,4,8,0,6,0,2,3] [] [] t56447 = true := by
  dsimp only [t56447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93054_ok]
  decide +kernel
def t56446 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t56446_ok : checkTreeNode 12 85 10 [1,0,7,0,4,8,0,6,0,2,3] [9] [] t56446 = true := by
  decide +kernel
def t56445 : CertTree := (.branch false t93049 [(3,t93050),(5,t93051),(6,t93052),(8,t93053)])
theorem t56445_ok : checkTreeNode 12 85 10 [1,8,7,0,4,0,0,6,0,2,3] [] [] t56445 = true := by
  dsimp only [t56445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93049_ok,t93050_ok,t93051_ok,t93052_ok,t93053_ok]
  decide +kernel
def t30223 : CertTree := (.conflictDup 6 8 8 11)
theorem t30223_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,6,8,2,3] [] [] t30223 = true := by
  decide +kernel
def t30222 : CertTree := (.branch false t56484 [(1,t56485),(2,t56486),(3,t56487),(8,t56488)])
theorem t30222_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,7,6,0,2,3] [] [] t30222 = true := by
  dsimp only [t30222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56484_ok,t56485_ok,t56486_ok,t56487_ok,t56488_ok]
  decide +kernel
def t30221 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30221_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,7,6,0,2,3] [] [] t30221 = true := by
  decide +kernel
def t30220 : CertTree := (.branch false t56479 [(1,t56480),(3,t56481),(5,t56482),(8,t56483)])
theorem t30220_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,7,6,0,2,3] [] [] t30220 = true := by
  dsimp only [t30220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56479_ok,t56480_ok,t56481_ok,t56482_ok,t56483_ok]
  decide +kernel
def t30219 : CertTree := (.advance 0 2 t56478)
theorem t30219_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,7,6,0,2,3] [] [] t30219 = true := by
  dsimp only [t30219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56478_ok]
  decide +kernel
def t30218 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t30218_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,7,6,0,2,3] [8] [] t30218 = true := by
  decide +kernel
def t30217 : CertTree := (.dual 10001 [(234,p 0x2e59cc1ce51e6922082),(351,p 0x2a39cc1ce51a5922082),(351,p 0x2639cc1ce51a58e1882),(204,p 0x2639cc1ce51a48e1882),(410,p 0xf1ce61648e1882),(146,p 0xf1ce61648a1082),(29,p 0xf1ce61638a1082),(1140,p 0x1ce71238a1082)] [])
theorem t30217_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,0,6,8,2,3] [] [] t30217 = true := by
  decide +kernel
def t30216 : CertTree := (.branch false t56473 [(1,t56474),(2,t56475),(3,t56476),(8,t56477)])
theorem t30216_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,8,6,0,2,3] [] [] t30216 = true := by
  dsimp only [t30216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56473_ok,t56474_ok,t56475_ok,t56476_ok,t56477_ok]
  decide +kernel
def t30215 : CertTree := (.branch false t56468 [(1,t56469),(2,t56470),(6,t56471),(8,t56472)])
theorem t30215_ok : checkTreeNode 12 85 9 [1,0,0,8,4,7,0,6,0,2,3] [] [] t30215 = true := by
  dsimp only [t30215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56468_ok,t56469_ok,t56470_ok,t56471_ok,t56472_ok]
  decide +kernel
def t30214 : CertTree := (.branch false t56463 [(1,t56464),(3,t56465),(6,t56466),(8,t56467)])
theorem t30214_ok : checkTreeNode 12 85 9 [1,0,8,0,4,7,0,6,0,2,3] [] [] t30214 = true := by
  dsimp only [t30214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56463_ok,t56464_ok,t56465_ok,t56466_ok,t56467_ok]
  decide +kernel
def t30213 : CertTree := (.advance 0 2 t56462)
theorem t30213_ok : checkTreeNode 12 85 9 [1,8,0,0,4,7,0,6,0,2,3] [] [] t30213 = true := by
  dsimp only [t30213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56462_ok]
  decide +kernel
def t30212 : CertTree := (.dual 48 [(2,p 0x172d282e49cc20e51e6962882),(1,p 0x172d282641cc1ce51a5922082),(2,p 0x172d282241cc1ce51a4922082),(3,p 0x1694911ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t30212_ok : checkTreeNode 12 85 9 [1,0,0,0,4,7,0,6,0,2,3] [8] [] t30212 = true := by
  decide +kernel
def t30211 : CertTree := (.dual 10001 [(234,p 0x2eb8e62873106922082),(351,p 0x2a78e62863105922082),(351,p 0x2678e628631058e1882),(204,p 0x2678e628631048e1882),(410,p 0xf3c631448e1882),(146,p 0xf3c631448a1082),(29,p 0xf3c631438a1082),(1140,p 0x3c631838a1082)] [])
theorem t30211_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,0,6,8,2,3] [] [] t30211 = true := by
  decide +kernel
def t30210 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t30210_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,8,6,0,2,3] [] [] t30210 = true := by
  decide +kernel
def t30209 : CertTree := (.branch false t56457 [(1,t56458),(2,t56459),(6,t56460),(8,t56461)])
theorem t30209_ok : checkTreeNode 12 85 9 [1,0,0,7,4,8,0,6,0,2,3] [] [] t30209 = true := by
  dsimp only [t30209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56457_ok,t56458_ok,t56459_ok,t56460_ok,t56461_ok]
  decide +kernel
def t30208 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30208_ok : checkTreeNode 12 85 9 [1,0,8,7,4,0,0,6,0,2,3] [] [] t30208 = true := by
  decide +kernel
def t30207 : CertTree := (.advance 0 2 t56456)
theorem t30207_ok : checkTreeNode 12 85 9 [1,8,0,7,4,0,0,6,0,2,3] [] [] t30207 = true := by
  dsimp only [t30207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56456_ok]
  decide +kernel
def t30206 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t30206_ok : checkTreeNode 12 85 9 [1,0,0,7,4,0,0,6,0,2,3] [8] [] t30206 = true := by
  decide +kernel
def t30205 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t30205_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,6,8,2,3] [] [] t30205 = true := by
  decide +kernel
def t30204 : CertTree := (.branch false t56451 [(1,t56452),(3,t56453),(5,t56454),(8,t56455)])
theorem t30204_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,8,6,0,2,3] [] [] t30204 = true := by
  dsimp only [t30204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56451_ok,t56452_ok,t56453_ok,t56454_ok,t56455_ok]
  decide +kernel
def t30203 : CertTree := (.branch false t56446 [(1,t56447),(3,t56448),(6,t56449),(8,t56450)])
theorem t30203_ok : checkTreeNode 12 85 9 [1,0,7,0,4,8,0,6,0,2,3] [] [] t30203 = true := by
  dsimp only [t30203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56446_ok,t56447_ok,t56448_ok,t56449_ok,t56450_ok]
  decide +kernel
def t30202 : CertTree := (.dual 10000 [(114,p 0xb9694174c8314398818c3162882),(454,p 0xb969417448314398818c3162882),(227,p 0xb969417447314318818c3162882),(455,p 0xb969411447314318818c3162882)] [])
theorem t30202_ok : checkTreeNode 12 85 9 [1,0,7,8,4,0,0,6,0,2,3] [] [] t30202 = true := by
  decide +kernel
def t30201 : CertTree := (.advance 0 2 t56445)
theorem t30201_ok : checkTreeNode 12 85 9 [1,8,7,0,4,0,0,6,0,2,3] [] [] t30201 = true := by
  dsimp only [t30201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56445_ok]
  decide +kernel
def t30200 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t30200_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,0,6,0,2,3] [8] [] t30200 = true := by
  decide +kernel
def t15300 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t15300_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,0,0,2,3] [7] [] t15300 = true := by
  decide +kernel
def t15284 : CertTree := (.dual 10001 [(234,p 0x5d71cc51e6922082),(351,p 0x54f1cc51a5922082),(351,p 0x4cf1cc51a58e1882),(204,p 0x4cf1cc51a48e1882),(410,p 0x3cf18c51648e1882),(146,p 0x3cf18c51648a1082),(29,p 0x3cf18c51638a1082),(1140,p 0xf18c61238a1082)] [])
theorem t15284_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,0,6,7,2,3] [] [] t15284 = true := by
  decide +kernel
def t15283 : CertTree := (.branch false t30218 [(1,t30219),(2,t30220),(3,t30221),(5,t30222),(8,t30223)])
theorem t15283_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,7,6,0,2,3] [] [] t15283 = true := by
  dsimp only [t15283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30218_ok,t30219_ok,t30220_ok,t30221_ok,t30222_ok,t30223_ok]
  decide +kernel
def t15282 : CertTree := (.branch false t30212 [(1,t30213),(2,t30214),(3,t30215),(6,t30216),(8,t30217)])
theorem t15282_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,0,6,0,2,3] [] [] t15282 = true := by
  dsimp only [t15282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30212_ok,t30213_ok,t30214_ok,t30215_ok,t30216_ok,t30217_ok]
  decide +kernel
def t15281 : CertTree := (.branch false t30206 [(1,t30207),(2,t30208),(5,t30209),(6,t30210),(8,t30211)])
theorem t15281_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,0,6,0,2,3] [] [] t15281 = true := by
  dsimp only [t15281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30206_ok,t30207_ok,t30208_ok,t30209_ok,t30210_ok,t30211_ok]
  decide +kernel
def t15280 : CertTree := (.branch false t30200 [(1,t30201),(3,t30202),(5,t30203),(6,t30204),(8,t30205)])
theorem t15280_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,0,6,0,2,3] [] [] t15280 = true := by
  dsimp only [t15280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30200_ok,t30201_ok,t30202_ok,t30203_ok,t30204_ok,t30205_ok]
  decide +kernel
end Pure12L85
