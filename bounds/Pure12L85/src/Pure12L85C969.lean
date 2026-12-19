import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210048 : CertTree := (.conflictDup 3 5 8 11)
theorem t210048_ok : checkTreeNode 12 85 16 [3,1,10,13,9,8,12,6,15,5,2] [] [] t210048 = true := by
  decide +kernel
def t210047 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210047_ok : checkTreeNode 12 85 16 [3,1,10,13,9,8,12,6,0,5,2] [15] [] t210047 = true := by
  decide +kernel
def t207470 : CertTree := (.branch false t210047 [(8,t210048)])
theorem t207470_ok : checkTreeNode 12 85 15 [3,1,10,13,9,8,12,6,0,5,2] [] [] t207470 = true := by
  dsimp only [t207470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210047_ok,t210048_ok]
  decide +kernel
def t200422 : CertTree := (.conflictDup 4 6 7 9)
theorem t200422_ok : checkTreeNode 12 85 14 [3,1,11,0,10,9,8,6,13,5,2] [] [] t200422 = true := by
  decide +kernel
def t200421 : CertTree := (.conflictDup 3 5 5 8)
theorem t200421_ok : checkTreeNode 12 85 14 [3,1,11,13,10,9,8,6,0,5,2] [] [] t200421 = true := by
  decide +kernel
def t200420 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200420_ok : checkTreeNode 12 85 14 [3,1,11,0,10,9,8,6,0,5,2] [13] [] t200420 = true := by
  decide +kernel
def t200419 : CertTree := (.dual 2 [(1,p 0x314a)] [])
theorem t200419_ok : checkTreeNode 12 85 14 [3,1,11,10,0,9,8,6,13,5,2] [] [] t200419 = true := by
  decide +kernel
def t200418 : CertTree := (.conflictDup 3 5 5 8)
theorem t200418_ok : checkTreeNode 12 85 14 [3,1,11,10,13,9,8,6,0,5,2] [] [] t200418 = true := by
  decide +kernel
def t200417 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t200417_ok : checkTreeNode 12 85 14 [3,1,11,10,0,9,8,6,0,5,2] [13] [] t200417 = true := by
  decide +kernel
def t200416 : CertTree := (.conflictDup 5 7 8 10)
theorem t200416_ok : checkTreeNode 12 85 14 [3,1,11,0,9,10,8,6,13,5,2] [] [] t200416 = true := by
  decide +kernel
def t200415 : CertTree := (.conflictDup 2 4 5 8)
theorem t200415_ok : checkTreeNode 12 85 14 [3,1,11,13,9,10,8,6,0,5,2] [] [] t200415 = true := by
  decide +kernel
def t200414 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200414_ok : checkTreeNode 12 85 14 [3,1,11,0,9,10,8,6,0,5,2] [13] [] t200414 = true := by
  decide +kernel
def t200413 : CertTree := (.conflictDup 1 4 7 11)
theorem t200413_ok : checkTreeNode 12 85 14 [3,1,13,10,9,12,8,6,11,5,2] [] [] t200413 = true := by
  decide +kernel
def t200412 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t200412_ok : checkTreeNode 12 85 14 [3,1,0,10,9,12,8,6,11,5,2] [13] [] t200412 = true := by
  decide +kernel
def t200411 : CertTree := (.conflictDup 3 5 7 9)
theorem t200411_ok : checkTreeNode 12 85 14 [3,1,11,10,9,0,8,6,13,5,2] [] [] t200411 = true := by
  decide +kernel
def t200410 : CertTree := (.conflictDup 2 4 5 7)
theorem t200410_ok : checkTreeNode 12 85 14 [3,1,11,10,9,13,8,6,0,5,2] [] [] t200410 = true := by
  decide +kernel
def t200409 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200409_ok : checkTreeNode 12 85 14 [3,1,11,10,9,0,8,6,0,5,2] [13] [] t200409 = true := by
  decide +kernel
def t200408 : CertTree := (.conflictDup 2 4 8 11)
theorem t200408_ok : checkTreeNode 12 85 14 [3,1,11,9,10,0,8,6,13,5,2] [] [] t200408 = true := by
  decide +kernel
def t200407 : CertTree := (.conflictDup 1 4 5 7)
theorem t200407_ok : checkTreeNode 12 85 14 [3,1,11,9,10,13,8,6,0,5,2] [] [] t200407 = true := by
  decide +kernel
def t200406 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200406_ok : checkTreeNode 12 85 14 [3,1,11,9,10,0,8,6,0,5,2] [13] [] t200406 = true := by
  decide +kernel
def t200405 : CertTree := (.conflictDup 5 7 8 10)
theorem t200405_ok : checkTreeNode 12 85 14 [3,1,11,0,9,8,10,6,13,5,2] [] [] t200405 = true := by
  decide +kernel
def t200404 : CertTree := (.conflictDup 2 4 5 8)
theorem t200404_ok : checkTreeNode 12 85 14 [3,1,11,13,9,8,10,6,0,5,2] [] [] t200404 = true := by
  decide +kernel
def t200403 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200403_ok : checkTreeNode 12 85 14 [3,1,11,0,9,8,10,6,0,5,2] [13] [] t200403 = true := by
  decide +kernel
def t200402 : CertTree := (.conflictDup 3 5 7 9)
theorem t200402_ok : checkTreeNode 12 85 14 [3,1,11,10,9,8,0,6,13,5,2] [] [] t200402 = true := by
  decide +kernel
def t200401 : CertTree := (.conflictDup 3 5 6 8)
theorem t200401_ok : checkTreeNode 12 85 14 [3,1,11,10,9,8,13,6,0,5,2] [] [] t200401 = true := by
  decide +kernel
def t200400 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200400_ok : checkTreeNode 12 85 14 [3,1,11,10,9,8,0,6,0,5,2] [13] [] t200400 = true := by
  decide +kernel
def t200399 : CertTree := (.conflictDup 5 7 8 11)
theorem t200399_ok : checkTreeNode 12 85 14 [3,1,10,0,9,8,12,6,13,5,2] [] [] t200399 = true := by
  decide +kernel
def t200398 : CertTree := (.advance 0 3 t207470)
theorem t200398_ok : checkTreeNode 12 85 14 [3,1,10,13,9,8,12,6,0,5,2] [] [] t200398 = true := by
  dsimp only [t200398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207470_ok]
  decide +kernel
def t200397 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t200397_ok : checkTreeNode 12 85 14 [3,1,10,0,9,8,12,6,0,5,2] [13] [] t200397 = true := by
  decide +kernel
def t200396 : CertTree := (.conflictDup 0 4 7 11)
theorem t200396_ok : checkTreeNode 12 85 14 [3,1,10,12,9,8,0,6,13,5,2] [] [] t200396 = true := by
  decide +kernel
def t200395 : CertTree := (.conflictDup 3 5 5 7)
theorem t200395_ok : checkTreeNode 12 85 14 [3,1,10,12,9,8,13,6,0,5,2] [] [] t200395 = true := by
  decide +kernel
def t200394 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200394_ok : checkTreeNode 12 85 14 [3,1,10,12,9,8,0,6,0,5,2] [13] [] t200394 = true := by
  decide +kernel
def t200393 : CertTree := (.conflictDup 2 4 8 11)
theorem t200393_ok : checkTreeNode 12 85 14 [3,1,11,9,10,8,0,6,13,5,2] [] [] t200393 = true := by
  decide +kernel
def t200392 : CertTree := (.conflictDup 3 5 6 8)
theorem t200392_ok : checkTreeNode 12 85 14 [3,1,11,9,10,8,13,6,0,5,2] [] [] t200392 = true := by
  decide +kernel
def t200391 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200391_ok : checkTreeNode 12 85 14 [3,1,11,9,10,8,0,6,0,5,2] [13] [] t200391 = true := by
  decide +kernel
def t183939 : CertTree := (.conflictDup 4 6 8 11)
theorem t183939_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,8,6,12,5,2] [] [] t183939 = true := by
  decide +kernel
def t183938 : CertTree := (.conflictDup 2 4 5 8)
theorem t183938_ok : checkTreeNode 12 85 13 [3,1,12,11,10,9,8,6,0,5,2] [] [] t183938 = true := by
  decide +kernel
def t183937 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183937_ok : checkTreeNode 12 85 13 [3,1,0,11,10,9,8,6,0,5,2] [12] [] t183937 = true := by
  decide +kernel
def t183936 : CertTree := (.branch false t200420 [(3,t200421),(8,t200422)])
theorem t183936_ok : checkTreeNode 12 85 13 [3,1,11,0,10,9,8,6,0,5,2] [] [] t183936 = true := by
  dsimp only [t183936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200420_ok,t200421_ok,t200422_ok]
  decide +kernel
def t183935 : CertTree := (.conflictDup 5 7 8 10)
theorem t183935_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,8,6,12,5,2] [] [] t183935 = true := by
  decide +kernel
def t183934 : CertTree := (.conflictDup 1 4 5 8)
theorem t183934_ok : checkTreeNode 12 85 13 [3,1,12,10,11,9,8,6,0,5,2] [] [] t183934 = true := by
  decide +kernel
def t183933 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183933_ok : checkTreeNode 12 85 13 [3,1,0,10,11,9,8,6,0,5,2] [12] [] t183933 = true := by
  decide +kernel
def t183932 : CertTree := (.branch false t200417 [(4,t200418),(8,t200419)])
theorem t183932_ok : checkTreeNode 12 85 13 [3,1,11,10,0,9,8,6,0,5,2] [] [] t183932 = true := by
  dsimp only [t183932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200417_ok,t200418_ok,t200419_ok]
  decide +kernel
def t183931 : CertTree := (.conflictDup 4 6 7 10)
theorem t183931_ok : checkTreeNode 12 85 13 [3,1,0,11,9,12,8,6,10,5,2] [] [] t183931 = true := by
  decide +kernel
def t183930 : CertTree := (.conflictDup 2 4 7 11)
theorem t183930_ok : checkTreeNode 12 85 13 [3,1,12,11,9,0,8,6,10,5,2] [] [] t183930 = true := by
  decide +kernel
def t183929 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183929_ok : checkTreeNode 12 85 13 [3,1,0,11,9,0,8,6,10,5,2] [12] [] t183929 = true := by
  decide +kernel
def t183928 : CertTree := (.conflictDup 4 6 8 11)
theorem t183928_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,8,6,12,5,2] [] [] t183928 = true := by
  decide +kernel
def t183927 : CertTree := (.conflictDup 1 4 5 8)
theorem t183927_ok : checkTreeNode 12 85 13 [3,1,12,11,9,10,8,6,0,5,2] [] [] t183927 = true := by
  decide +kernel
def t183926 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183926_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,8,6,0,5,2] [12] [] t183926 = true := by
  decide +kernel
def t183925 : CertTree := (.branch false t200414 [(3,t200415),(8,t200416)])
theorem t183925_ok : checkTreeNode 12 85 13 [3,1,11,0,9,10,8,6,0,5,2] [] [] t183925 = true := by
  dsimp only [t183925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200414_ok,t200415_ok,t200416_ok]
  decide +kernel
def t183924 : CertTree := (.branch false t200412 [(2,t200413)])
theorem t183924_ok : checkTreeNode 12 85 13 [3,1,0,10,9,12,8,6,11,5,2] [] [] t183924 = true := by
  dsimp only [t183924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200412_ok,t200413_ok]
  decide +kernel
def t183923 : CertTree := (.conflictDup 0 3 8 10)
theorem t183923_ok : checkTreeNode 12 85 13 [3,1,12,10,9,0,8,6,11,5,2] [] [] t183923 = true := by
  decide +kernel
def t183922 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183922_ok : checkTreeNode 12 85 13 [3,1,0,10,9,0,8,6,11,5,2] [12] [] t183922 = true := by
  decide +kernel
def t183921 : CertTree := (.branch false t200409 [(5,t200410),(8,t200411)])
theorem t183921_ok : checkTreeNode 12 85 13 [3,1,11,10,9,0,8,6,0,5,2] [] [] t183921 = true := by
  dsimp only [t183921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200409_ok,t200410_ok,t200411_ok]
  decide +kernel
def t183920 : CertTree := (.conflictDup 5 7 7 9)
theorem t183920_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,8,6,12,5,2] [] [] t183920 = true := by
  decide +kernel
def t183919 : CertTree := (.conflictDup 2 4 4 6)
theorem t183919_ok : checkTreeNode 12 85 13 [3,1,12,9,11,10,8,6,0,5,2] [] [] t183919 = true := by
  decide +kernel
def t183918 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183918_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,8,6,0,5,2] [12] [] t183918 = true := by
  decide +kernel
def t183917 : CertTree := (.conflictDup 4 6 7 10)
theorem t183917_ok : checkTreeNode 12 85 13 [3,1,0,9,10,12,8,6,11,5,2] [] [] t183917 = true := by
  decide +kernel
def t183916 : CertTree := (.conflictDup 0 3 8 10)
theorem t183916_ok : checkTreeNode 12 85 13 [3,1,12,9,10,0,8,6,11,5,2] [] [] t183916 = true := by
  decide +kernel
def t183915 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183915_ok : checkTreeNode 12 85 13 [3,1,0,9,10,0,8,6,11,5,2] [12] [] t183915 = true := by
  decide +kernel
def t183914 : CertTree := (.branch false t200406 [(5,t200407),(8,t200408)])
theorem t183914_ok : checkTreeNode 12 85 13 [3,1,11,9,10,0,8,6,0,5,2] [] [] t183914 = true := by
  dsimp only [t183914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200406_ok,t200407_ok,t200408_ok]
  decide +kernel
def t183913 : CertTree := (.conflictDup 5 7 8 10)
theorem t183913_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,9,6,12,5,2] [] [] t183913 = true := by
  decide +kernel
def t183912 : CertTree := (.conflictDup 2 4 5 8)
theorem t183912_ok : checkTreeNode 12 85 13 [3,1,12,11,10,8,9,6,0,5,2] [] [] t183912 = true := by
  decide +kernel
def t183911 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183911_ok : checkTreeNode 12 85 13 [3,1,0,11,10,8,9,6,0,5,2] [12] [] t183911 = true := by
  decide +kernel
def t183910 : CertTree := (.conflictDup 4 6 8 11)
theorem t183910_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,9,6,12,5,2] [] [] t183910 = true := by
  decide +kernel
def t183909 : CertTree := (.conflictDup 1 4 5 8)
theorem t183909_ok : checkTreeNode 12 85 13 [3,1,12,10,11,8,9,6,0,5,2] [] [] t183909 = true := by
  decide +kernel
def t183908 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183908_ok : checkTreeNode 12 85 13 [3,1,0,10,11,8,9,6,0,5,2] [12] [] t183908 = true := by
  decide +kernel
def t183907 : CertTree := (.conflictDup 4 6 8 10)
theorem t183907_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,10,6,12,5,2] [] [] t183907 = true := by
  decide +kernel
def t183906 : CertTree := (.conflictDup 0 3 6 8)
theorem t183906_ok : checkTreeNode 12 85 13 [3,1,12,11,9,8,10,6,0,5,2] [] [] t183906 = true := by
  decide +kernel
def t183905 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183905_ok : checkTreeNode 12 85 13 [3,1,0,11,9,8,10,6,0,5,2] [12] [] t183905 = true := by
  decide +kernel
def t183904 : CertTree := (.branch false t200403 [(3,t200404),(8,t200405)])
theorem t183904_ok : checkTreeNode 12 85 13 [3,1,11,0,9,8,10,6,0,5,2] [] [] t183904 = true := by
  dsimp only [t183904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200403_ok,t200404_ok,t200405_ok]
  decide +kernel
def t183903 : CertTree := (.branch false t200400 [(6,t200401),(8,t200402)])
theorem t183903_ok : checkTreeNode 12 85 13 [3,1,11,10,9,8,0,6,0,5,2] [] [] t183903 = true := by
  dsimp only [t183903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200400_ok,t200401_ok,t200402_ok]
  decide +kernel
def t183902 : CertTree := (.conflictDup 4 6 8 10)
theorem t183902_ok : checkTreeNode 12 85 13 [3,1,10,0,9,8,0,6,12,5,2] [] [] t183902 = true := by
  decide +kernel
def t183901 : CertTree := (.branch false t200397 [(3,t200398),(8,t200399)])
theorem t183901_ok : checkTreeNode 12 85 13 [3,1,10,0,9,8,12,6,0,5,2] [] [] t183901 = true := by
  dsimp only [t183901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200397_ok,t200398_ok,t200399_ok]
  decide +kernel
def t183900 : CertTree := (.branch false t200394 [(6,t200395),(8,t200396)])
theorem t183900_ok : checkTreeNode 12 85 13 [3,1,10,12,9,8,0,6,0,5,2] [] [] t183900 = true := by
  dsimp only [t183900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200394_ok,t200395_ok,t200396_ok]
  decide +kernel
def t183899 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t183899_ok : checkTreeNode 12 85 13 [3,1,10,0,9,8,0,6,0,5,2] [12] [] t183899 = true := by
  decide +kernel
def t183898 : CertTree := (.conflictDup 3 6 6 9)
theorem t183898_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,12,6,10,5,2] [] [] t183898 = true := by
  decide +kernel
def t183897 : CertTree := (.conflictDup 2 4 7 10)
theorem t183897_ok : checkTreeNode 12 85 13 [3,1,12,9,11,8,0,6,10,5,2] [] [] t183897 = true := by
  decide +kernel
def t183896 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t183896_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,0,6,10,5,2] [12] [] t183896 = true := by
  decide +kernel
def t183895 : CertTree := (.conflictDup 4 6 8 11)
theorem t183895_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,10,6,12,5,2] [] [] t183895 = true := by
  decide +kernel
def t183894 : CertTree := (.conflictDup 0 3 6 8)
theorem t183894_ok : checkTreeNode 12 85 13 [3,1,12,9,11,8,10,6,0,5,2] [] [] t183894 = true := by
  decide +kernel
def t183893 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183893_ok : checkTreeNode 12 85 13 [3,1,0,9,11,8,10,6,0,5,2] [12] [] t183893 = true := by
  decide +kernel
def t183892 : CertTree := (.branch false t200391 [(6,t200392),(8,t200393)])
theorem t183892_ok : checkTreeNode 12 85 13 [3,1,11,9,10,8,0,6,0,5,2] [] [] t183892 = true := by
  dsimp only [t183892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200391_ok,t200392_ok,t200393_ok]
  decide +kernel
def t183891 : CertTree := (.conflictDup 2 4 8 11)
theorem t183891_ok : checkTreeNode 12 85 13 [3,1,10,9,0,8,0,6,12,5,2] [] [] t183891 = true := by
  decide +kernel
def t183890 : CertTree := (.conflictDup 1 4 5 7)
theorem t183890_ok : checkTreeNode 12 85 13 [3,1,10,9,0,8,12,6,0,5,2] [] [] t183890 = true := by
  decide +kernel
def t183889 : CertTree := (.conflictDup 1 4 4 6)
theorem t183889_ok : checkTreeNode 12 85 13 [3,1,10,9,12,8,0,6,0,5,2] [] [] t183889 = true := by
  decide +kernel
def t183888 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t183888_ok : checkTreeNode 12 85 13 [3,1,10,9,0,8,0,6,0,5,2] [12] [] t183888 = true := by
  decide +kernel
def t154169 : CertTree := (.conflictDup 5 7 7 9)
theorem t154169_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,8,6,11,5,2] [] [] t154169 = true := by
  decide +kernel
def t154168 : CertTree := (.branch false t183937 [(2,t183938),(8,t183939)])
theorem t154168_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,8,6,0,5,2] [] [] t154168 = true := by
  dsimp only [t154168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183937_ok,t183938_ok,t183939_ok]
  decide +kernel
def t154167 : CertTree := (.advance 1 3 t183936)
theorem t154167_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,8,6,0,5,2] [] [] t154167 = true := by
  dsimp only [t154167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183936_ok]
  decide +kernel
def t154166 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154166_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,8,6,0,5,2] [11] [] t154166 = true := by
  decide +kernel
def t154165 : CertTree := (.conflictDup 5 7 7 9)
theorem t154165_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,8,6,11,5,2] [] [] t154165 = true := by
  decide +kernel
def t154164 : CertTree := (.branch false t183933 [(2,t183934),(8,t183935)])
theorem t154164_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,8,6,0,5,2] [] [] t154164 = true := by
  dsimp only [t154164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183933_ok,t183934_ok,t183935_ok]
  decide +kernel
def t154163 : CertTree := (.advance 1 3 t183932)
theorem t154163_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,8,6,0,5,2] [] [] t154163 = true := by
  dsimp only [t154163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183932_ok]
  decide +kernel
def t154162 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154162_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,8,6,0,5,2] [11] [] t154162 = true := by
  decide +kernel
def t154161 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t154161_ok : checkTreeNode 12 85 12 [3,1,0,0,9,11,8,6,10,5,2] [] [] t154161 = true := by
  decide +kernel
def t154160 : CertTree := (.branch false t183929 [(2,t183930),(5,t183931)])
theorem t154160_ok : checkTreeNode 12 85 12 [3,1,0,11,9,0,8,6,10,5,2] [] [] t154160 = true := by
  dsimp only [t154160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183929_ok,t183930_ok,t183931_ok]
  decide +kernel
def t154159 : CertTree := (.conflictDup 0 3 8 10)
theorem t154159_ok : checkTreeNode 12 85 12 [3,1,11,0,9,0,8,6,10,5,2] [] [] t154159 = true := by
  decide +kernel
def t154158 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t154158_ok : checkTreeNode 12 85 12 [3,1,0,0,9,0,8,6,10,5,2] [11] [] t154158 = true := by
  decide +kernel
def t154157 : CertTree := (.conflictDup 5 7 8 11)
theorem t154157_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,8,6,11,5,2] [] [] t154157 = true := by
  decide +kernel
def t154156 : CertTree := (.branch false t183926 [(2,t183927),(8,t183928)])
theorem t154156_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,8,6,0,5,2] [] [] t154156 = true := by
  dsimp only [t154156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183926_ok,t183927_ok,t183928_ok]
  decide +kernel
def t154155 : CertTree := (.advance 1 3 t183925)
theorem t154155_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,8,6,0,5,2] [] [] t154155 = true := by
  dsimp only [t154155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183925_ok]
  decide +kernel
def t154154 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154154_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,8,6,0,5,2] [11] [] t154154 = true := by
  decide +kernel
def t154153 : CertTree := (.branch false t183922 [(2,t183923),(5,t183924)])
theorem t154153_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,8,6,11,5,2] [] [] t154153 = true := by
  dsimp only [t154153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183922_ok,t183923_ok,t183924_ok]
  decide +kernel
def t154152 : CertTree := (.conflictDup 3 5 5 7)
theorem t154152_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,8,6,0,5,2] [] [] t154152 = true := by
  decide +kernel
def t154151 : CertTree := (.advance 1 3 t183921)
theorem t154151_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,8,6,0,5,2] [] [] t154151 = true := by
  dsimp only [t154151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183921_ok]
  decide +kernel
def t154150 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154150_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,8,6,0,5,2] [11] [] t154150 = true := by
  decide +kernel
def t154149 : CertTree := (.conflictDup 5 7 8 11)
theorem t154149_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,8,6,11,5,2] [] [] t154149 = true := by
  decide +kernel
def t154148 : CertTree := (.branch false t183918 [(2,t183919),(8,t183920)])
theorem t154148_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,8,6,0,5,2] [] [] t154148 = true := by
  dsimp only [t154148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183918_ok,t183919_ok,t183920_ok]
  decide +kernel
def t154147 : CertTree := (.conflictDup 0 4 5 8)
theorem t154147_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,8,6,0,5,2] [] [] t154147 = true := by
  decide +kernel
def t154146 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154146_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,8,6,0,5,2] [11] [] t154146 = true := by
  decide +kernel
def t154145 : CertTree := (.branch false t183915 [(2,t183916),(5,t183917)])
theorem t154145_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,8,6,11,5,2] [] [] t154145 = true := by
  dsimp only [t154145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183915_ok,t183916_ok,t183917_ok]
  decide +kernel
def t154144 : CertTree := (.conflictDup 3 5 5 7)
theorem t154144_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,8,6,0,5,2] [] [] t154144 = true := by
  decide +kernel
def t154143 : CertTree := (.advance 1 3 t183914)
theorem t154143_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,8,6,0,5,2] [] [] t154143 = true := by
  dsimp only [t154143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183914_ok]
  decide +kernel
def t154142 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t154142_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,8,6,0,5,2] [11] [] t154142 = true := by
  decide +kernel
def t154141 : CertTree := (.conflictDup 4 6 8 11)
theorem t154141_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,9,6,11,5,2] [] [] t154141 = true := by
  decide +kernel
def t154140 : CertTree := (.branch false t183911 [(2,t183912),(8,t183913)])
theorem t154140_ok : checkTreeNode 12 85 12 [3,1,0,11,10,8,9,6,0,5,2] [] [] t154140 = true := by
  dsimp only [t154140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183911_ok,t183912_ok,t183913_ok]
  decide +kernel
def t154139 : CertTree := (.conflictDup 0 3 6 8)
theorem t154139_ok : checkTreeNode 12 85 12 [3,1,11,0,10,8,9,6,0,5,2] [] [] t154139 = true := by
  decide +kernel
def t154138 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154138_ok : checkTreeNode 12 85 12 [3,1,0,0,10,8,9,6,0,5,2] [11] [] t154138 = true := by
  decide +kernel
def t154137 : CertTree := (.conflictDup 5 7 7 9)
theorem t154137_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,9,6,11,5,2] [] [] t154137 = true := by
  decide +kernel
def t154136 : CertTree := (.branch false t183908 [(2,t183909),(8,t183910)])
theorem t154136_ok : checkTreeNode 12 85 12 [3,1,0,10,11,8,9,6,0,5,2] [] [] t154136 = true := by
  dsimp only [t154136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183908_ok,t183909_ok,t183910_ok]
  decide +kernel
def t154135 : CertTree := (.conflictDup 0 3 6 8)
theorem t154135_ok : checkTreeNode 12 85 12 [3,1,11,10,0,8,9,6,0,5,2] [] [] t154135 = true := by
  decide +kernel
def t154134 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154134_ok : checkTreeNode 12 85 12 [3,1,0,10,0,8,9,6,0,5,2] [11] [] t154134 = true := by
  decide +kernel
def t154133 : CertTree := (.conflictDup 5 7 8 11)
theorem t154133_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,10,6,11,5,2] [] [] t154133 = true := by
  decide +kernel
def t154132 : CertTree := (.branch false t183905 [(2,t183906),(8,t183907)])
theorem t154132_ok : checkTreeNode 12 85 12 [3,1,0,11,9,8,10,6,0,5,2] [] [] t154132 = true := by
  dsimp only [t154132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183905_ok,t183906_ok,t183907_ok]
  decide +kernel
def t154131 : CertTree := (.advance 1 3 t183904)
theorem t154131_ok : checkTreeNode 12 85 12 [3,1,11,0,9,8,10,6,0,5,2] [] [] t154131 = true := by
  dsimp only [t154131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183904_ok]
  decide +kernel
def t154130 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t154130_ok : checkTreeNode 12 85 12 [3,1,0,0,9,8,10,6,0,5,2] [11] [] t154130 = true := by
  decide +kernel
def t154129 : CertTree := (.conflictDup 4 6 7 9)
theorem t154129_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,0,6,11,5,2] [] [] t154129 = true := by
  decide +kernel
def t154128 : CertTree := (.conflictDup 4 6 6 8)
theorem t154128_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,11,6,0,5,2] [] [] t154128 = true := by
  decide +kernel
def t154127 : CertTree := (.advance 1 3 t183903)
theorem t154127_ok : checkTreeNode 12 85 12 [3,1,11,10,9,8,0,6,0,5,2] [] [] t154127 = true := by
  dsimp only [t154127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183903_ok]
  decide +kernel
def t154126 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154126_ok : checkTreeNode 12 85 12 [3,1,0,10,9,8,0,6,0,5,2] [11] [] t154126 = true := by
  decide +kernel
def t154125 : CertTree := (.branch false t183899 [(3,t183900),(6,t183901),(8,t183902)])
theorem t154125_ok : checkTreeNode 12 85 12 [3,1,10,0,9,8,0,6,0,5,2] [] [] t154125 = true := by
  dsimp only [t154125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183899_ok,t183900_ok,t183901_ok,t183902_ok]
  decide +kernel
def t154124 : CertTree := (.conflictDup 6 8 8 11)
theorem t154124_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,11,6,10,5,2] [] [] t154124 = true := by
  decide +kernel
def t154123 : CertTree := (.branch false t183896 [(2,t183897),(6,t183898)])
theorem t154123_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,0,6,10,5,2] [] [] t154123 = true := by
  dsimp only [t154123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183896_ok,t183897_ok,t183898_ok]
  decide +kernel
def t154122 : CertTree := (.conflictDup 0 3 8 10)
theorem t154122_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,0,6,10,5,2] [] [] t154122 = true := by
  decide +kernel
def t154121 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t154121_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,0,6,10,5,2] [11] [] t154121 = true := by
  decide +kernel
def t154120 : CertTree := (.conflictDup 5 7 8 11)
theorem t154120_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,10,6,11,5,2] [] [] t154120 = true := by
  decide +kernel
def t154119 : CertTree := (.branch false t183893 [(2,t183894),(8,t183895)])
theorem t154119_ok : checkTreeNode 12 85 12 [3,1,0,9,11,8,10,6,0,5,2] [] [] t154119 = true := by
  dsimp only [t154119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183893_ok,t183894_ok,t183895_ok]
  decide +kernel
def t154118 : CertTree := (.conflictDup 0 4 5 8)
theorem t154118_ok : checkTreeNode 12 85 12 [3,1,11,9,0,8,10,6,0,5,2] [] [] t154118 = true := by
  decide +kernel
def t154117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t154117_ok : checkTreeNode 12 85 12 [3,1,0,9,0,8,10,6,0,5,2] [11] [] t154117 = true := by
  decide +kernel
def t154116 : CertTree := (.conflictDup 4 6 8 11)
theorem t154116_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,0,6,11,5,2] [] [] t154116 = true := by
  decide +kernel
def t154115 : CertTree := (.conflictDup 3 5 5 7)
theorem t154115_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,11,6,0,5,2] [] [] t154115 = true := by
  decide +kernel
def t154114 : CertTree := (.advance 1 3 t183892)
theorem t154114_ok : checkTreeNode 12 85 12 [3,1,11,9,10,8,0,6,0,5,2] [] [] t154114 = true := by
  dsimp only [t154114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183892_ok]
  decide +kernel
def t154113 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t154113_ok : checkTreeNode 12 85 12 [3,1,0,9,10,8,0,6,0,5,2] [11] [] t154113 = true := by
  decide +kernel
def t154112 : CertTree := (.branch false t183888 [(4,t183889),(6,t183890),(8,t183891)])
theorem t154112_ok : checkTreeNode 12 85 12 [3,1,10,9,0,8,0,6,0,5,2] [] [] t154112 = true := by
  dsimp only [t154112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183888_ok,t183889_ok,t183890_ok,t183891_ok]
  decide +kernel
def t114324 : CertTree := (.conflictDup 5 7 8 11)
theorem t114324_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,8,6,10,5,2] [] [] t114324 = true := by
  decide +kernel
def t114323 : CertTree := (.branch false t154166 [(2,t154167),(3,t154168),(8,t154169)])
theorem t114323_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,8,6,0,5,2] [] [] t114323 = true := by
  dsimp only [t114323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154166_ok,t154167_ok,t154168_ok,t154169_ok]
  decide +kernel
def t114322 : CertTree := (.branch false t154162 [(2,t154163),(4,t154164),(8,t154165)])
theorem t114322_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,8,6,0,5,2] [] [] t114322 = true := by
  dsimp only [t114322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154162_ok,t154163_ok,t154164_ok,t154165_ok]
  decide +kernel
def t114321 : CertTree := (.conflictDup 0 3 6 8)
theorem t114321_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,8,6,0,5,2] [] [] t114321 = true := by
  decide +kernel
def t114320 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114320_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,8,6,0,5,2] [10] [] t114320 = true := by
  decide +kernel
def t114319 : CertTree := (.branch false t154158 [(2,t154159),(3,t154160),(5,t154161)])
theorem t114319_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,8,6,10,5,2] [] [] t114319 = true := by
  dsimp only [t114319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154158_ok,t154159_ok,t154160_ok,t154161_ok]
  decide +kernel
def t114318 : CertTree := (.branch false t154154 [(2,t154155),(3,t154156),(8,t154157)])
theorem t114318_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,8,6,0,5,2] [] [] t114318 = true := by
  dsimp only [t114318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154154_ok,t154155_ok,t154156_ok,t154157_ok]
  decide +kernel
def t114317 : CertTree := (.branch false t154150 [(2,t154151),(5,t154152),(8,t154153)])
theorem t114317_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,8,6,0,5,2] [] [] t114317 = true := by
  dsimp only [t114317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154150_ok,t154151_ok,t154152_ok,t154153_ok]
  decide +kernel
def t114316 : CertTree := (.conflictDup 0 3 6 8)
theorem t114316_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,8,6,0,5,2] [] [] t114316 = true := by
  decide +kernel
def t114315 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t114315_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,8,6,0,5,2] [10] [] t114315 = true := by
  decide +kernel
def t114314 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t114314_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,8,6,10,5,2] [] [] t114314 = true := by
  decide +kernel
def t114313 : CertTree := (.branch false t154146 [(2,t154147),(4,t154148),(8,t154149)])
theorem t114313_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,8,6,0,5,2] [] [] t114313 = true := by
  dsimp only [t114313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154146_ok,t154147_ok,t154148_ok,t154149_ok]
  decide +kernel
def t114312 : CertTree := (.branch false t154142 [(2,t154143),(5,t154144),(8,t154145)])
theorem t114312_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,8,6,0,5,2] [] [] t114312 = true := by
  dsimp only [t114312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154142_ok,t154143_ok,t154144_ok,t154145_ok]
  decide +kernel
def t114311 : CertTree := (.conflictDup 0 3 6 8)
theorem t114311_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,8,6,0,5,2] [] [] t114311 = true := by
  decide +kernel
def t114310 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t114310_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,8,6,0,5,2] [10] [] t114310 = true := by
  decide +kernel
def t114309 : CertTree := (.conflictDup 5 7 8 11)
theorem t114309_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,9,6,10,5,2] [] [] t114309 = true := by
  decide +kernel
def t114308 : CertTree := (.branch false t154138 [(2,t154139),(3,t154140),(8,t154141)])
theorem t114308_ok : checkTreeNode 12 85 11 [3,1,0,0,10,8,9,6,0,5,2] [] [] t114308 = true := by
  dsimp only [t114308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154138_ok,t154139_ok,t154140_ok,t154141_ok]
  decide +kernel
def t114307 : CertTree := (.branch false t154134 [(2,t154135),(4,t154136),(8,t154137)])
theorem t114307_ok : checkTreeNode 12 85 11 [3,1,0,10,0,8,9,6,0,5,2] [] [] t114307 = true := by
  dsimp only [t114307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154134_ok,t154135_ok,t154136_ok,t154137_ok]
  decide +kernel
def t114306 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t114306_ok : checkTreeNode 12 85 11 [3,1,10,0,0,8,9,6,0,5,2] [] [] t114306 = true := by
  decide +kernel
def t114305 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t114305_ok : checkTreeNode 12 85 11 [3,1,0,0,0,8,9,6,0,5,2] [10] [] t114305 = true := by
  decide +kernel
def t114304 : CertTree := (.conflictDup 4 6 8 11)
theorem t114304_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,0,6,10,5,2] [] [] t114304 = true := by
  decide +kernel
def t114303 : CertTree := (.branch false t154130 [(2,t154131),(3,t154132),(8,t154133)])
theorem t114303_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,10,6,0,5,2] [] [] t114303 = true := by
  dsimp only [t114303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154130_ok,t154131_ok,t154132_ok,t154133_ok]
  decide +kernel
def t114302 : CertTree := (.branch false t154126 [(2,t154127),(6,t154128),(8,t154129)])
theorem t114302_ok : checkTreeNode 12 85 11 [3,1,0,10,9,8,0,6,0,5,2] [] [] t114302 = true := by
  dsimp only [t114302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154126_ok,t154127_ok,t154128_ok,t154129_ok]
  decide +kernel
def t114301 : CertTree := (.advance 1 3 t154125)
theorem t114301_ok : checkTreeNode 12 85 11 [3,1,10,0,9,8,0,6,0,5,2] [] [] t114301 = true := by
  dsimp only [t114301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154125_ok]
  decide +kernel
def t114300 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t114300_ok : checkTreeNode 12 85 11 [3,1,0,0,9,8,0,6,0,5,2] [10] [] t114300 = true := by
  decide +kernel
def t114299 : CertTree := (.branch false t154121 [(2,t154122),(4,t154123),(6,t154124)])
theorem t114299_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,0,6,10,5,2] [] [] t114299 = true := by
  dsimp only [t114299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154121_ok,t154122_ok,t154123_ok,t154124_ok]
  decide +kernel
def t114298 : CertTree := (.branch false t154117 [(2,t154118),(4,t154119),(8,t154120)])
theorem t114298_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,10,6,0,5,2] [] [] t114298 = true := by
  dsimp only [t114298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154117_ok,t154118_ok,t154119_ok,t154120_ok]
  decide +kernel
def t114297 : CertTree := (.branch false t154113 [(2,t154114),(6,t154115),(8,t154116)])
theorem t114297_ok : checkTreeNode 12 85 11 [3,1,0,9,10,8,0,6,0,5,2] [] [] t114297 = true := by
  dsimp only [t114297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154113_ok,t154114_ok,t154115_ok,t154116_ok]
  decide +kernel
def t114296 : CertTree := (.advance 1 3 t154112)
theorem t114296_ok : checkTreeNode 12 85 11 [3,1,10,9,0,8,0,6,0,5,2] [] [] t114296 = true := by
  dsimp only [t114296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154112_ok]
  decide +kernel
def t114295 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t114295_ok : checkTreeNode 12 85 11 [3,1,0,9,0,8,0,6,0,5,2] [10] [] t114295 = true := by
  decide +kernel
def t75187 : CertTree := (.conflictDup 6 8 8 10)
theorem t75187_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,8,6,9,5,2] [] [] t75187 = true := by
  decide +kernel
def t75186 : CertTree := (.branch false t114320 [(2,t114321),(3,t114322),(4,t114323),(8,t114324)])
theorem t75186_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,8,6,0,5,2] [] [] t75186 = true := by
  dsimp only [t75186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114320_ok,t114321_ok,t114322_ok,t114323_ok,t114324_ok]
  decide +kernel
def t75185 : CertTree := (.branch false t114315 [(2,t114316),(3,t114317),(5,t114318),(8,t114319)])
theorem t75185_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,8,6,0,5,2] [] [] t75185 = true := by
  dsimp only [t75185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114315_ok,t114316_ok,t114317_ok,t114318_ok,t114319_ok]
  decide +kernel
def t75184 : CertTree := (.branch false t114310 [(2,t114311),(4,t114312),(5,t114313),(8,t114314)])
theorem t75184_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,8,6,0,5,2] [] [] t75184 = true := by
  dsimp only [t75184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114310_ok,t114311_ok,t114312_ok,t114313_ok,t114314_ok]
  decide +kernel
def t75183 : CertTree := (.dual 2 [(1,p 0xa4a46962108),(1,p 0x6962108)] [])
theorem t75183_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,8,6,0,5,2] [] [] t75183 = true := by
  decide +kernel
def t75182 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t75182_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,8,6,0,5,2] [9] [] t75182 = true := by
  decide +kernel
def t75181 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t75181_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,0,6,9,5,2] [] [] t75181 = true := by
  decide +kernel
def t75180 : CertTree := (.branch false t114305 [(2,t114306),(3,t114307),(4,t114308),(8,t114309)])
theorem t75180_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,9,6,0,5,2] [] [] t75180 = true := by
  dsimp only [t75180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114305_ok,t114306_ok,t114307_ok,t114308_ok,t114309_ok]
  decide +kernel
def t75179 : CertTree := (.branch false t114300 [(2,t114301),(3,t114302),(6,t114303),(8,t114304)])
theorem t75179_ok : checkTreeNode 12 85 10 [3,1,0,0,9,8,0,6,0,5,2] [] [] t75179 = true := by
  dsimp only [t75179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114300_ok,t114301_ok,t114302_ok,t114303_ok,t114304_ok]
  decide +kernel
def t75178 : CertTree := (.branch false t114295 [(2,t114296),(4,t114297),(6,t114298),(8,t114299)])
theorem t75178_ok : checkTreeNode 12 85 10 [3,1,0,9,0,8,0,6,0,5,2] [] [] t75178 = true := by
  dsimp only [t75178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114295_ok,t114296_ok,t114297_ok,t114298_ok,t114299_ok]
  decide +kernel
def t75177 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t75177_ok : checkTreeNode 12 85 10 [3,1,9,0,0,8,0,6,0,5,2] [] [] t75177 = true := by
  decide +kernel
def t75176 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t75176_ok : checkTreeNode 12 85 10 [3,1,0,0,0,8,0,6,0,5,2] [9] [] t75176 = true := by
  decide +kernel
def t40411 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t40411_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,0,6,8,5,2] [] [] t40411 = true := by
  decide +kernel
def t40410 : CertTree := (.branch false t75182 [(2,t75183),(3,t75184),(4,t75185),(5,t75186),(8,t75187)])
theorem t40410_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,8,6,0,5,2] [] [] t40410 = true := by
  dsimp only [t40410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75182_ok,t75183_ok,t75184_ok,t75185_ok,t75186_ok,t75187_ok]
  decide +kernel
def t40409 : CertTree := (.branch false t75176 [(2,t75177),(3,t75178),(4,t75179),(6,t75180),(8,t75181)])
theorem t40409_ok : checkTreeNode 12 85 9 [3,1,0,0,0,8,0,6,0,5,2] [] [] t40409 = true := by
  dsimp only [t40409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75176_ok,t75177_ok,t75178_ok,t75179_ok,t75180_ok,t75181_ok]
  decide +kernel
end Pure12L85
