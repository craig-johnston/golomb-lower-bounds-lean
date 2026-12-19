import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210028 : CertTree := (.conflictDup 1 5 7 11)
theorem t210028_ok : checkTreeNode 12 85 16 [3,1,15,10,6,8,5,12,11,7,2] [] [] t210028 = true := by
  decide +kernel
def t210027 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210027_ok : checkTreeNode 12 85 16 [3,1,0,10,6,8,5,12,11,7,2] [15] [] t210027 = true := by
  decide +kernel
def t210026 : CertTree := (.conflictDup 3 6 7 9)
theorem t210026_ok : checkTreeNode 12 85 16 [3,1,0,11,6,7,5,9,15,8,2] [] [] t210026 = true := by
  decide +kernel
def t210025 : CertTree := (.conflictDup 1 4 4 8)
theorem t210025_ok : checkTreeNode 12 85 16 [3,1,15,11,6,7,5,9,0,8,2] [] [] t210025 = true := by
  decide +kernel
def t210024 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t210024_ok : checkTreeNode 12 85 16 [3,1,0,11,6,7,5,9,0,8,2] [15] [] t210024 = true := by
  decide +kernel
def t207359 : CertTree := (.conflictDup 5 7 8 11)
theorem t207359_ok : checkTreeNode 12 85 15 [3,1,11,0,6,14,5,8,10,7,2] [] [] t207359 = true := by
  decide +kernel
def t207358 : CertTree := (.conflictDup 2 4 7 10)
theorem t207358_ok : checkTreeNode 12 85 15 [3,1,11,14,6,0,5,8,10,7,2] [] [] t207358 = true := by
  decide +kernel
def t207357 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207357_ok : checkTreeNode 12 85 15 [3,1,11,0,6,0,5,8,10,7,2] [14] [] t207357 = true := by
  decide +kernel
def t207356 : CertTree := (.conflictDup 2 4 8 10)
theorem t207356_ok : checkTreeNode 12 85 15 [3,1,11,10,6,0,5,8,14,7,2] [] [] t207356 = true := by
  decide +kernel
def t207355 : CertTree := (.conflictDup 2 5 5 8)
theorem t207355_ok : checkTreeNode 12 85 15 [3,1,11,10,6,14,5,8,0,7,2] [] [] t207355 = true := by
  decide +kernel
def t207354 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t207354_ok : checkTreeNode 12 85 15 [3,1,11,10,6,0,5,8,0,7,2] [14] [] t207354 = true := by
  decide +kernel
def t207353 : CertTree := (.branch false t210027 [(2,t210028)])
theorem t207353_ok : checkTreeNode 12 85 15 [3,1,0,10,6,8,5,12,11,7,2] [] [] t207353 = true := by
  dsimp only [t207353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210027_ok,t210028_ok]
  decide +kernel
def t207352 : CertTree := (.conflictDup 4 6 8 11)
theorem t207352_ok : checkTreeNode 12 85 15 [3,1,8,0,6,14,5,10,7,11,2] [] [] t207352 = true := by
  decide +kernel
def t207351 : CertTree := (.conflictDup 3 5 8 11)
theorem t207351_ok : checkTreeNode 12 85 15 [3,1,8,14,6,0,5,10,7,11,2] [] [] t207351 = true := by
  decide +kernel
def t207350 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t207350_ok : checkTreeNode 12 85 15 [3,1,8,0,6,0,5,10,7,11,2] [14] [] t207350 = true := by
  decide +kernel
def t207349 : CertTree := (.conflictDup 4 7 7 9)
theorem t207349_ok : checkTreeNode 12 85 15 [3,1,8,0,6,10,5,14,7,11,2] [] [] t207349 = true := by
  decide +kernel
def t207348 : CertTree := (.conflictDup 3 5 8 11)
theorem t207348_ok : checkTreeNode 12 85 15 [3,1,8,14,6,10,5,0,7,11,2] [] [] t207348 = true := by
  decide +kernel
def t207347 : CertTree := (.dual 48 [(2,p 0x172d0712830841478c41852082902),(1,p 0xb92838841868a41842082102),(2,p 0xb90838841868841842082102),(3,p 0x44841c2908),(1,p 0x84202108)] [])
theorem t207347_ok : checkTreeNode 12 85 15 [3,1,8,0,6,10,5,0,7,11,2] [14] [] t207347 = true := by
  decide +kernel
def t207346 : CertTree := (.branch false t210024 [(2,t210025),(8,t210026)])
theorem t207346_ok : checkTreeNode 12 85 15 [3,1,0,11,6,7,5,9,0,8,2] [] [] t207346 = true := by
  dsimp only [t207346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210024_ok,t210025_ok,t210026_ok]
  decide +kernel
def t207345 : CertTree := (.conflictDup 6 8 8 10)
theorem t207345_ok : checkTreeNode 12 85 15 [3,1,0,9,6,7,5,14,11,8,2] [] [] t207345 = true := by
  decide +kernel
def t207344 : CertTree := (.conflictDup 0 3 4 7)
theorem t207344_ok : checkTreeNode 12 85 15 [3,1,14,9,6,7,5,0,11,8,2] [] [] t207344 = true := by
  decide +kernel
def t207343 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207343_ok : checkTreeNode 12 85 15 [3,1,0,9,6,7,5,0,11,8,2] [14] [] t207343 = true := by
  decide +kernel
def t207342 : CertTree := (.conflictDup 3 6 8 10)
theorem t207342_ok : checkTreeNode 12 85 15 [3,1,0,9,6,7,5,11,14,8,2] [] [] t207342 = true := by
  decide +kernel
def t207341 : CertTree := (.conflictDup 2 4 5 8)
theorem t207341_ok : checkTreeNode 12 85 15 [3,1,14,9,6,7,5,11,0,8,2] [] [] t207341 = true := by
  decide +kernel
def t207340 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207340_ok : checkTreeNode 12 85 15 [3,1,0,9,6,7,5,11,0,8,2] [14] [] t207340 = true := by
  decide +kernel
def t207339 : CertTree := (.conflictDup 6 8 8 11)
theorem t207339_ok : checkTreeNode 12 85 15 [3,1,0,10,6,7,5,14,8,9,2] [] [] t207339 = true := by
  decide +kernel
def t207338 : CertTree := (.conflictDup 0 3 4 7)
theorem t207338_ok : checkTreeNode 12 85 15 [3,1,14,10,6,7,5,0,8,9,2] [] [] t207338 = true := by
  decide +kernel
def t207337 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207337_ok : checkTreeNode 12 85 15 [3,1,0,10,6,7,5,0,8,9,2] [14] [] t207337 = true := by
  decide +kernel
def t199963 : CertTree := (.conflictDup 2 5 7 10)
theorem t199963_ok : checkTreeNode 12 85 14 [3,1,10,12,6,0,5,13,8,7,2] [] [] t199963 = true := by
  decide +kernel
def t199962 : CertTree := (.conflictDup 3 5 5 7)
theorem t199962_ok : checkTreeNode 12 85 14 [3,1,10,12,6,13,5,0,8,7,2] [] [] t199962 = true := by
  decide +kernel
def t199961 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t199961_ok : checkTreeNode 12 85 14 [3,1,10,12,6,0,5,0,8,7,2] [13] [] t199961 = true := by
  decide +kernel
def t199960 : CertTree := (.branch false t207357 [(3,t207358),(5,t207359)])
theorem t199960_ok : checkTreeNode 12 85 14 [3,1,11,0,6,0,5,8,10,7,2] [] [] t199960 = true := by
  dsimp only [t199960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207357_ok,t207358_ok,t207359_ok]
  decide +kernel
def t199959 : CertTree := (.branch false t207354 [(5,t207355),(8,t207356)])
theorem t199959_ok : checkTreeNode 12 85 14 [3,1,11,10,6,0,5,8,0,7,2] [] [] t199959 = true := by
  dsimp only [t199959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207354_ok,t207355_ok,t207356_ok]
  decide +kernel
def t199958 : CertTree := (.advance 4 6 t207353)
theorem t199958_ok : checkTreeNode 12 85 14 [3,1,0,10,6,8,5,12,11,7,2] [] [] t199958 = true := by
  dsimp only [t199958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207353_ok]
  decide +kernel
def t199957 : CertTree := (.conflictDup 2 6 6 11)
theorem t199957_ok : checkTreeNode 12 85 14 [3,1,13,8,6,10,5,12,11,7,2] [] [] t199957 = true := by
  decide +kernel
def t199956 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199956_ok : checkTreeNode 12 85 14 [3,1,0,8,6,10,5,12,11,7,2] [13] [] t199956 = true := by
  decide +kernel
def t199955 : CertTree := (.branch false t207350 [(3,t207351),(5,t207352)])
theorem t199955_ok : checkTreeNode 12 85 14 [3,1,8,0,6,0,5,10,7,11,2] [] [] t199955 = true := by
  dsimp only [t199955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207350_ok,t207351_ok,t207352_ok]
  decide +kernel
def t199954 : CertTree := (.branch false t207347 [(3,t207348),(7,t207349)])
theorem t199954_ok : checkTreeNode 12 85 14 [3,1,8,0,6,10,5,0,7,11,2] [] [] t199954 = true := by
  dsimp only [t199954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207347_ok,t207348_ok,t207349_ok]
  decide +kernel
def t199953 : CertTree := (.conflictDup 5 8 8 10)
theorem t199953_ok : checkTreeNode 12 85 14 [3,1,0,11,6,9,5,7,13,8,2] [] [] t199953 = true := by
  decide +kernel
def t199952 : CertTree := (.conflictDup 1 3 5 7)
theorem t199952_ok : checkTreeNode 12 85 14 [3,1,13,11,6,9,5,7,0,8,2] [] [] t199952 = true := by
  decide +kernel
def t199951 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199951_ok : checkTreeNode 12 85 14 [3,1,0,11,6,9,5,7,0,8,2] [13] [] t199951 = true := by
  decide +kernel
def t199950 : CertTree := (.conflictDup 5 8 8 11)
theorem t199950_ok : checkTreeNode 12 85 14 [3,1,0,9,6,11,5,7,13,8,2] [] [] t199950 = true := by
  decide +kernel
def t199949 : CertTree := (.conflictDup 1 4 5 8)
theorem t199949_ok : checkTreeNode 12 85 14 [3,1,13,9,6,11,5,7,0,8,2] [] [] t199949 = true := by
  decide +kernel
def t199948 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199948_ok : checkTreeNode 12 85 14 [3,1,0,9,6,11,5,7,0,8,2] [13] [] t199948 = true := by
  decide +kernel
def t199947 : CertTree := (.advance 6 8 t207346)
theorem t199947_ok : checkTreeNode 12 85 14 [3,1,0,11,6,7,5,9,0,8,2] [] [] t199947 = true := by
  dsimp only [t199947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207346_ok]
  decide +kernel
def t199946 : CertTree := (.branch false t207343 [(2,t207344),(7,t207345)])
theorem t199946_ok : checkTreeNode 12 85 14 [3,1,0,9,6,7,5,0,11,8,2] [] [] t199946 = true := by
  dsimp only [t199946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207343_ok,t207344_ok,t207345_ok]
  decide +kernel
def t199945 : CertTree := (.branch false t207340 [(2,t207341),(8,t207342)])
theorem t199945_ok : checkTreeNode 12 85 14 [3,1,0,9,6,7,5,11,0,8,2] [] [] t199945 = true := by
  dsimp only [t199945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207340_ok,t207341_ok,t207342_ok]
  decide +kernel
def t199944 : CertTree := (.branch false t207337 [(2,t207338),(7,t207339)])
theorem t199944_ok : checkTreeNode 12 85 14 [3,1,0,10,6,7,5,0,8,9,2] [] [] t199944 = true := by
  dsimp only [t199944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207337_ok,t207338_ok,t207339_ok]
  decide +kernel
def t182873 : CertTree := (.conflictDup 6 8 8 11)
theorem t182873_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,5,12,8,7,2] [] [] t182873 = true := by
  decide +kernel
def t182872 : CertTree := (.conflictDup 5 7 8 11)
theorem t182872_ok : checkTreeNode 12 85 13 [3,1,10,0,6,12,5,0,8,7,2] [] [] t182872 = true := by
  decide +kernel
def t182871 : CertTree := (.branch false t199961 [(5,t199962),(7,t199963)])
theorem t182871_ok : checkTreeNode 12 85 13 [3,1,10,12,6,0,5,0,8,7,2] [] [] t182871 = true := by
  dsimp only [t182871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199961_ok,t199962_ok,t199963_ok]
  decide +kernel
def t182870 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t182870_ok : checkTreeNode 12 85 13 [3,1,10,0,6,0,5,0,8,7,2] [12] [] t182870 = true := by
  decide +kernel
def t182869 : CertTree := (.advance 6 8 t199960)
theorem t182869_ok : checkTreeNode 12 85 13 [3,1,11,0,6,0,5,8,10,7,2] [] [] t182869 = true := by
  dsimp only [t182869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199960_ok]
  decide +kernel
def t182868 : CertTree := (.conflictDup 3 5 8 10)
theorem t182868_ok : checkTreeNode 12 85 13 [3,1,0,12,6,10,5,8,11,7,2] [] [] t182868 = true := by
  decide +kernel
def t182867 : CertTree := (.conflictDup 1 3 6 8)
theorem t182867_ok : checkTreeNode 12 85 13 [3,1,12,0,6,10,5,8,11,7,2] [] [] t182867 = true := by
  decide +kernel
def t182866 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182866_ok : checkTreeNode 12 85 13 [3,1,0,0,6,10,5,8,11,7,2] [12] [] t182866 = true := by
  decide +kernel
def t182865 : CertTree := (.conflictDup 4 7 8 11)
theorem t182865_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,5,8,12,7,2] [] [] t182865 = true := by
  decide +kernel
def t182864 : CertTree := (.conflictDup 1 3 6 8)
theorem t182864_ok : checkTreeNode 12 85 13 [3,1,12,11,6,10,5,8,0,7,2] [] [] t182864 = true := by
  decide +kernel
def t182863 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182863_ok : checkTreeNode 12 85 13 [3,1,0,11,6,10,5,8,0,7,2] [12] [] t182863 = true := by
  decide +kernel
def t182862 : CertTree := (.conflictDup 4 6 8 10)
theorem t182862_ok : checkTreeNode 12 85 13 [3,1,0,10,6,12,5,8,11,7,2] [] [] t182862 = true := by
  decide +kernel
def t182861 : CertTree := (.conflictDup 2 5 7 11)
theorem t182861_ok : checkTreeNode 12 85 13 [3,1,12,10,6,0,5,8,11,7,2] [] [] t182861 = true := by
  decide +kernel
def t182860 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182860_ok : checkTreeNode 12 85 13 [3,1,0,10,6,0,5,8,11,7,2] [12] [] t182860 = true := by
  decide +kernel
def t182859 : CertTree := (.advance 6 8 t199959)
theorem t182859_ok : checkTreeNode 12 85 13 [3,1,11,10,6,0,5,8,0,7,2] [] [] t182859 = true := by
  dsimp only [t182859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199959_ok]
  decide +kernel
def t182858 : CertTree := (.conflictDup 3 5 8 10)
theorem t182858_ok : checkTreeNode 12 85 13 [3,1,0,12,6,8,5,10,11,7,2] [] [] t182858 = true := by
  decide +kernel
def t182857 : CertTree := (.conflictDup 1 3 5 7)
theorem t182857_ok : checkTreeNode 12 85 13 [3,1,12,0,6,8,5,10,11,7,2] [] [] t182857 = true := by
  decide +kernel
def t182856 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t182856_ok : checkTreeNode 12 85 13 [3,1,0,0,6,8,5,10,11,7,2] [12] [] t182856 = true := by
  decide +kernel
def t182855 : CertTree := (.conflictDup 4 7 8 10)
theorem t182855_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,5,10,12,7,2] [] [] t182855 = true := by
  decide +kernel
def t182854 : CertTree := (.conflictDup 2 4 5 8)
theorem t182854_ok : checkTreeNode 12 85 13 [3,1,12,11,6,8,5,10,0,7,2] [] [] t182854 = true := by
  decide +kernel
def t182853 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182853_ok : checkTreeNode 12 85 13 [3,1,0,11,6,8,5,10,0,7,2] [12] [] t182853 = true := by
  decide +kernel
def t182852 : CertTree := (.advance 5 7 t199958)
theorem t182852_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,5,12,11,7,2] [] [] t182852 = true := by
  dsimp only [t182852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199958_ok]
  decide +kernel
def t182851 : CertTree := (.conflictDup 1 3 5 7)
theorem t182851_ok : checkTreeNode 12 85 13 [3,1,12,10,6,8,5,0,11,7,2] [] [] t182851 = true := by
  decide +kernel
def t182850 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182850_ok : checkTreeNode 12 85 13 [3,1,0,10,6,8,5,0,11,7,2] [12] [] t182850 = true := by
  decide +kernel
def t182849 : CertTree := (.conflictDup 5 7 8 10)
theorem t182849_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,5,11,10,7,2] [] [] t182849 = true := by
  decide +kernel
def t182848 : CertTree := (.conflictDup 0 5 7 11)
theorem t182848_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,5,11,10,7,2] [] [] t182848 = true := by
  decide +kernel
def t182847 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182847_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,5,11,10,7,2] [12] [] t182847 = true := by
  decide +kernel
def t182846 : CertTree := (.conflictDup 4 6 8 10)
theorem t182846_ok : checkTreeNode 12 85 13 [3,1,0,8,6,12,5,10,11,7,2] [] [] t182846 = true := by
  decide +kernel
def t182845 : CertTree := (.conflictDup 2 4 8 11)
theorem t182845_ok : checkTreeNode 12 85 13 [3,1,12,8,6,0,5,10,11,7,2] [] [] t182845 = true := by
  decide +kernel
def t182844 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182844_ok : checkTreeNode 12 85 13 [3,1,0,8,6,0,5,10,11,7,2] [12] [] t182844 = true := by
  decide +kernel
def t182843 : CertTree := (.conflictDup 4 7 7 9)
theorem t182843_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,5,10,12,7,2] [] [] t182843 = true := by
  decide +kernel
def t182842 : CertTree := (.conflictDup 2 5 5 8)
theorem t182842_ok : checkTreeNode 12 85 13 [3,1,12,8,6,11,5,10,0,7,2] [] [] t182842 = true := by
  decide +kernel
def t182841 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182841_ok : checkTreeNode 12 85 13 [3,1,0,8,6,11,5,10,0,7,2] [12] [] t182841 = true := by
  decide +kernel
def t182840 : CertTree := (.branch false t199956 [(2,t199957)])
theorem t182840_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,5,12,11,7,2] [] [] t182840 = true := by
  dsimp only [t182840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199956_ok,t199957_ok]
  decide +kernel
def t182839 : CertTree := (.conflictDup 2 4 8 11)
theorem t182839_ok : checkTreeNode 12 85 13 [3,1,12,8,6,10,5,0,11,7,2] [] [] t182839 = true := by
  decide +kernel
def t182838 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182838_ok : checkTreeNode 12 85 13 [3,1,0,8,6,10,5,0,11,7,2] [12] [] t182838 = true := by
  decide +kernel
def t182837 : CertTree := (.advance 9 11 t199955)
theorem t182837_ok : checkTreeNode 12 85 13 [3,1,8,0,6,0,5,10,7,11,2] [] [] t182837 = true := by
  dsimp only [t182837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199955_ok]
  decide +kernel
def t182836 : CertTree := (.advance 9 11 t199954)
theorem t182836_ok : checkTreeNode 12 85 13 [3,1,8,0,6,10,5,0,7,11,2] [] [] t182836 = true := by
  dsimp only [t182836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199954_ok]
  decide +kernel
def t182835 : CertTree := (.branch false t199951 [(2,t199952),(8,t199953)])
theorem t182835_ok : checkTreeNode 12 85 13 [3,1,0,11,6,9,5,7,0,8,2] [] [] t182835 = true := by
  dsimp only [t182835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199951_ok,t199952_ok,t199953_ok]
  decide +kernel
def t182834 : CertTree := (.branch false t199948 [(2,t199949),(8,t199950)])
theorem t182834_ok : checkTreeNode 12 85 13 [3,1,0,9,6,11,5,7,0,8,2] [] [] t182834 = true := by
  dsimp only [t182834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199948_ok,t199949_ok,t199950_ok]
  decide +kernel
def t182833 : CertTree := (.advance 4 6 t199947)
theorem t182833_ok : checkTreeNode 12 85 13 [3,1,0,11,6,7,5,9,0,8,2] [] [] t182833 = true := by
  dsimp only [t182833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199947_ok]
  decide +kernel
def t182832 : CertTree := (.advance 4 6 t199946)
theorem t182832_ok : checkTreeNode 12 85 13 [3,1,0,9,6,7,5,0,11,8,2] [] [] t182832 = true := by
  dsimp only [t182832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199946_ok]
  decide +kernel
def t182831 : CertTree := (.advance 4 6 t199945)
theorem t182831_ok : checkTreeNode 12 85 13 [3,1,0,9,6,7,5,11,0,8,2] [] [] t182831 = true := by
  dsimp only [t182831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199945_ok]
  decide +kernel
def t182830 : CertTree := (.advance 4 6 t199944)
theorem t182830_ok : checkTreeNode 12 85 13 [3,1,0,10,6,7,5,0,8,9,2] [] [] t182830 = true := by
  dsimp only [t182830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199944_ok]
  decide +kernel
def t152773 : CertTree := (.conflictDup 3 5 6 8)
theorem t152773_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,5,11,8,7,2] [] [] t152773 = true := by
  decide +kernel
def t152772 : CertTree := (.conflictDup 4 6 8 11)
theorem t152772_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,5,0,8,7,2] [] [] t152772 = true := by
  decide +kernel
def t152771 : CertTree := (.conflictDup 0 3 8 10)
theorem t152771_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,5,0,8,7,2] [] [] t152771 = true := by
  decide +kernel
def t152770 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152770_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,5,0,8,7,2] [11] [] t152770 = true := by
  decide +kernel
def t152769 : CertTree := (.branch false t182870 [(3,t182871),(5,t182872),(7,t182873)])
theorem t152769_ok : checkTreeNode 12 85 12 [3,1,10,0,6,0,5,0,8,7,2] [] [] t152769 = true := by
  dsimp only [t152769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182870_ok,t182871_ok,t182872_ok,t182873_ok]
  decide +kernel
def t152768 : CertTree := (.conflictDup 4 6 8 10)
theorem t152768_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,5,8,10,7,2] [] [] t152768 = true := by
  decide +kernel
def t152767 : CertTree := (.conflictDup 3 5 8 10)
theorem t152767_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,5,8,10,7,2] [] [] t152767 = true := by
  decide +kernel
def t152766 : CertTree := (.advance 1 3 t182869)
theorem t152766_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,5,8,10,7,2] [] [] t152766 = true := by
  dsimp only [t152766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182869_ok]
  decide +kernel
def t152765 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t152765_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,5,8,10,7,2] [11] [] t152765 = true := by
  decide +kernel
def t152764 : CertTree := (.branch false t182866 [(2,t182867),(3,t182868)])
theorem t152764_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,5,8,11,7,2] [] [] t152764 = true := by
  dsimp only [t152764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182866_ok,t182867_ok,t182868_ok]
  decide +kernel
def t152763 : CertTree := (.branch false t182863 [(2,t182864),(8,t182865)])
theorem t152763_ok : checkTreeNode 12 85 12 [3,1,0,11,6,10,5,8,0,7,2] [] [] t152763 = true := by
  dsimp only [t152763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182863_ok,t182864_ok,t182865_ok]
  decide +kernel
def t152762 : CertTree := (.conflictDup 0 3 5 7)
theorem t152762_ok : checkTreeNode 12 85 12 [3,1,11,0,6,10,5,8,0,7,2] [] [] t152762 = true := by
  decide +kernel
def t152761 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152761_ok : checkTreeNode 12 85 12 [3,1,0,0,6,10,5,8,0,7,2] [11] [] t152761 = true := by
  decide +kernel
def t152760 : CertTree := (.branch false t182860 [(2,t182861),(5,t182862)])
theorem t152760_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,5,8,11,7,2] [] [] t152760 = true := by
  dsimp only [t152760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182860_ok,t182861_ok,t182862_ok]
  decide +kernel
def t152759 : CertTree := (.conflictDup 3 5 5 7)
theorem t152759_ok : checkTreeNode 12 85 12 [3,1,0,10,6,11,5,8,0,7,2] [] [] t152759 = true := by
  decide +kernel
def t152758 : CertTree := (.advance 1 3 t182859)
theorem t152758_ok : checkTreeNode 12 85 12 [3,1,11,10,6,0,5,8,0,7,2] [] [] t152758 = true := by
  dsimp only [t152758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182859_ok]
  decide +kernel
def t152757 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152757_ok : checkTreeNode 12 85 12 [3,1,0,10,6,0,5,8,0,7,2] [11] [] t152757 = true := by
  decide +kernel
def t152756 : CertTree := (.branch false t182856 [(2,t182857),(3,t182858)])
theorem t152756_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,5,10,11,7,2] [] [] t152756 = true := by
  dsimp only [t152756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182856_ok,t182857_ok,t182858_ok]
  decide +kernel
def t152755 : CertTree := (.branch false t182853 [(2,t182854),(8,t182855)])
theorem t152755_ok : checkTreeNode 12 85 12 [3,1,0,11,6,8,5,10,0,7,2] [] [] t152755 = true := by
  dsimp only [t152755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182853_ok,t182854_ok,t182855_ok]
  decide +kernel
def t152754 : CertTree := (.conflictDup 0 3 6 8)
theorem t152754_ok : checkTreeNode 12 85 12 [3,1,11,0,6,8,5,10,0,7,2] [] [] t152754 = true := by
  decide +kernel
def t152753 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152753_ok : checkTreeNode 12 85 12 [3,1,0,0,6,8,5,10,0,7,2] [11] [] t152753 = true := by
  decide +kernel
def t152752 : CertTree := (.branch false t182850 [(2,t182851),(7,t182852)])
theorem t152752_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,5,0,11,7,2] [] [] t152752 = true := by
  dsimp only [t152752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182850_ok,t182851_ok,t182852_ok]
  decide +kernel
def t152751 : CertTree := (.conflictDup 3 5 6 8)
theorem t152751_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,5,11,0,7,2] [] [] t152751 = true := by
  decide +kernel
def t152750 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t152750_ok : checkTreeNode 12 85 12 [3,1,11,10,6,8,5,0,0,7,2] [] [] t152750 = true := by
  decide +kernel
def t152749 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152749_ok : checkTreeNode 12 85 12 [3,1,0,10,6,8,5,0,0,7,2] [11] [] t152749 = true := by
  decide +kernel
def t152748 : CertTree := (.branch false t182847 [(2,t182848),(5,t182849)])
theorem t152748_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,5,11,10,7,2] [] [] t152748 = true := by
  dsimp only [t152748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182847_ok,t182848_ok,t182849_ok]
  decide +kernel
def t152747 : CertTree := (.conflictDup 4 6 8 10)
theorem t152747_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,5,0,10,7,2] [] [] t152747 = true := by
  decide +kernel
def t152746 : CertTree := (.conflictDup 2 4 8 11)
theorem t152746_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,5,0,10,7,2] [] [] t152746 = true := by
  decide +kernel
def t152745 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152745_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,5,0,10,7,2] [11] [] t152745 = true := by
  decide +kernel
def t152744 : CertTree := (.branch false t182844 [(2,t182845),(5,t182846)])
theorem t152744_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,5,10,11,7,2] [] [] t152744 = true := by
  dsimp only [t152744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182844_ok,t182845_ok,t182846_ok]
  decide +kernel
def t152743 : CertTree := (.branch false t182841 [(2,t182842),(8,t182843)])
theorem t152743_ok : checkTreeNode 12 85 12 [3,1,0,8,6,11,5,10,0,7,2] [] [] t152743 = true := by
  dsimp only [t152743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182841_ok,t182842_ok,t182843_ok]
  decide +kernel
def t152742 : CertTree := (.conflictDup 0 3 6 8)
theorem t152742_ok : checkTreeNode 12 85 12 [3,1,11,8,6,0,5,10,0,7,2] [] [] t152742 = true := by
  decide +kernel
def t152741 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152741_ok : checkTreeNode 12 85 12 [3,1,0,8,6,0,5,10,0,7,2] [11] [] t152741 = true := by
  decide +kernel
def t152740 : CertTree := (.branch false t182838 [(2,t182839),(7,t182840)])
theorem t152740_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,5,0,11,7,2] [] [] t152740 = true := by
  dsimp only [t152740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182838_ok,t182839_ok,t182840_ok]
  decide +kernel
def t152739 : CertTree := (.conflictDup 4 6 6 8)
theorem t152739_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,5,11,0,7,2] [] [] t152739 = true := by
  decide +kernel
def t152738 : CertTree := (.conflictDup 0 3 5 7)
theorem t152738_ok : checkTreeNode 12 85 12 [3,1,11,8,6,10,5,0,0,7,2] [] [] t152738 = true := by
  decide +kernel
def t152737 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152737_ok : checkTreeNode 12 85 12 [3,1,0,8,6,10,5,0,0,7,2] [11] [] t152737 = true := by
  decide +kernel
def t152736 : CertTree := (.conflictDup 4 6 8 11)
theorem t152736_ok : checkTreeNode 12 85 12 [3,1,0,0,6,11,5,9,7,8,2] [] [] t152736 = true := by
  decide +kernel
def t152735 : CertTree := (.conflictDup 3 5 8 11)
theorem t152735_ok : checkTreeNode 12 85 12 [3,1,0,11,6,0,5,9,7,8,2] [] [] t152735 = true := by
  decide +kernel
def t152734 : CertTree := (.conflictDup 0 3 8 10)
theorem t152734_ok : checkTreeNode 12 85 12 [3,1,11,0,6,0,5,9,7,8,2] [] [] t152734 = true := by
  decide +kernel
def t152733 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t152733_ok : checkTreeNode 12 85 12 [3,1,0,0,6,0,5,9,7,8,2] [11] [] t152733 = true := by
  decide +kernel
def t152732 : CertTree := (.advance 0 3 t182837)
theorem t152732_ok : checkTreeNode 12 85 12 [3,1,8,0,6,0,5,10,7,11,2] [] [] t152732 = true := by
  dsimp only [t152732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182837_ok]
  decide +kernel
def t152731 : CertTree := (.conflictDup 4 6 7 9)
theorem t152731_ok : checkTreeNode 12 85 12 [3,1,8,0,6,11,5,10,7,0,2] [] [] t152731 = true := by
  decide +kernel
def t152730 : CertTree := (.conflictDup 3 5 7 9)
theorem t152730_ok : checkTreeNode 12 85 12 [3,1,8,11,6,0,5,10,7,0,2] [] [] t152730 = true := by
  decide +kernel
def t152729 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t152729_ok : checkTreeNode 12 85 12 [3,1,8,0,6,0,5,10,7,0,2] [11] [] t152729 = true := by
  decide +kernel
def t152728 : CertTree := (.advance 0 3 t182836)
theorem t152728_ok : checkTreeNode 12 85 12 [3,1,8,0,6,10,5,0,7,11,2] [] [] t152728 = true := by
  dsimp only [t152728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182836_ok]
  decide +kernel
def t152727 : CertTree := (.conflictDup 4 6 6 8)
theorem t152727_ok : checkTreeNode 12 85 12 [3,1,8,0,6,10,5,11,7,0,2] [] [] t152727 = true := by
  decide +kernel
def t152726 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t152726_ok : checkTreeNode 12 85 12 [3,1,8,11,6,10,5,0,7,0,2] [] [] t152726 = true := by
  decide +kernel
def t152725 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t152725_ok : checkTreeNode 12 85 12 [3,1,8,0,6,10,5,0,7,0,2] [11] [] t152725 = true := by
  decide +kernel
def t152724 : CertTree := (.conflictDup 5 8 8 11)
theorem t152724_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,5,7,11,8,2] [] [] t152724 = true := by
  decide +kernel
def t152723 : CertTree := (.advance 6 8 t182835)
theorem t152723_ok : checkTreeNode 12 85 12 [3,1,0,11,6,9,5,7,0,8,2] [] [] t152723 = true := by
  dsimp only [t152723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182835_ok]
  decide +kernel
def t152722 : CertTree := (.conflictDup 1 3 6 8)
theorem t152722_ok : checkTreeNode 12 85 12 [3,1,11,0,6,9,5,7,0,8,2] [] [] t152722 = true := by
  decide +kernel
def t152721 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152721_ok : checkTreeNode 12 85 12 [3,1,0,0,6,9,5,7,0,8,2] [11] [] t152721 = true := by
  decide +kernel
def t152720 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t152720_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,5,7,11,8,2] [] [] t152720 = true := by
  decide +kernel
def t152719 : CertTree := (.advance 6 8 t182834)
theorem t152719_ok : checkTreeNode 12 85 12 [3,1,0,9,6,11,5,7,0,8,2] [] [] t152719 = true := by
  dsimp only [t152719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182834_ok]
  decide +kernel
def t152718 : CertTree := (.conflictDup 1 3 6 8)
theorem t152718_ok : checkTreeNode 12 85 12 [3,1,11,9,6,0,5,7,0,8,2] [] [] t152718 = true := by
  decide +kernel
def t152717 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152717_ok : checkTreeNode 12 85 12 [3,1,0,9,6,0,5,7,0,8,2] [11] [] t152717 = true := by
  decide +kernel
def t152716 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t152716_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,5,11,9,8,2] [] [] t152716 = true := by
  decide +kernel
def t152715 : CertTree := (.conflictDup 3 5 8 10)
theorem t152715_ok : checkTreeNode 12 85 12 [3,1,0,11,6,7,5,0,9,8,2] [] [] t152715 = true := by
  decide +kernel
def t152714 : CertTree := (.conflictDup 1 3 5 7)
theorem t152714_ok : checkTreeNode 12 85 12 [3,1,11,0,6,7,5,0,9,8,2] [] [] t152714 = true := by
  decide +kernel
def t152713 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t152713_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,5,0,9,8,2] [11] [] t152713 = true := by
  decide +kernel
def t152712 : CertTree := (.conflictDup 5 8 8 11)
theorem t152712_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,5,9,11,8,2] [] [] t152712 = true := by
  decide +kernel
def t152711 : CertTree := (.advance 5 7 t182833)
theorem t152711_ok : checkTreeNode 12 85 12 [3,1,0,11,6,7,5,9,0,8,2] [] [] t152711 = true := by
  dsimp only [t152711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182833_ok]
  decide +kernel
def t152710 : CertTree := (.conflictDup 1 3 5 7)
theorem t152710_ok : checkTreeNode 12 85 12 [3,1,11,0,6,7,5,9,0,8,2] [] [] t152710 = true := by
  decide +kernel
def t152709 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152709_ok : checkTreeNode 12 85 12 [3,1,0,0,6,7,5,9,0,8,2] [11] [] t152709 = true := by
  decide +kernel
def t152708 : CertTree := (.advance 5 7 t182832)
theorem t152708_ok : checkTreeNode 12 85 12 [3,1,0,9,6,7,5,0,11,8,2] [] [] t152708 = true := by
  dsimp only [t152708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182832_ok]
  decide +kernel
def t152707 : CertTree := (.advance 5 7 t182831)
theorem t152707_ok : checkTreeNode 12 85 12 [3,1,0,9,6,7,5,11,0,8,2] [] [] t152707 = true := by
  dsimp only [t152707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182831_ok]
  decide +kernel
def t152706 : CertTree := (.conflictDup 1 3 5 7)
theorem t152706_ok : checkTreeNode 12 85 12 [3,1,11,9,6,7,5,0,0,8,2] [] [] t152706 = true := by
  decide +kernel
def t152705 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152705_ok : checkTreeNode 12 85 12 [3,1,0,9,6,7,5,0,0,8,2] [11] [] t152705 = true := by
  decide +kernel
def t152704 : CertTree := (.advance 5 7 t182830)
theorem t152704_ok : checkTreeNode 12 85 12 [3,1,0,10,6,7,5,0,8,9,2] [] [] t152704 = true := by
  dsimp only [t152704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182830_ok]
  decide +kernel
def t113093 : CertTree := (.conflictDup 6 8 8 10)
theorem t113093_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,5,10,8,7,2] [] [] t113093 = true := by
  decide +kernel
def t113092 : CertTree := (.conflictDup 5 7 8 10)
theorem t113092_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,5,0,8,7,2] [] [] t113092 = true := by
  decide +kernel
def t113091 : CertTree := (.branch false t152770 [(2,t152771),(5,t152772),(7,t152773)])
theorem t113091_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,5,0,8,7,2] [] [] t113091 = true := by
  dsimp only [t113091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152770_ok,t152771_ok,t152772_ok,t152773_ok]
  decide +kernel
def t113090 : CertTree := (.advance 1 3 t152769)
theorem t113090_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,5,0,8,7,2] [] [] t113090 = true := by
  dsimp only [t113090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152769_ok]
  decide +kernel
def t113089 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113089_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,5,0,8,7,2] [10] [] t113089 = true := by
  decide +kernel
def t113088 : CertTree := (.branch false t152765 [(2,t152766),(3,t152767),(5,t152768)])
theorem t113088_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,5,8,10,7,2] [] [] t113088 = true := by
  dsimp only [t113088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152765_ok,t152766_ok,t152767_ok,t152768_ok]
  decide +kernel
def t113087 : CertTree := (.branch false t152761 [(2,t152762),(3,t152763),(8,t152764)])
theorem t113087_ok : checkTreeNode 12 85 11 [3,1,0,0,6,10,5,8,0,7,2] [] [] t113087 = true := by
  dsimp only [t113087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152761_ok,t152762_ok,t152763_ok,t152764_ok]
  decide +kernel
def t113086 : CertTree := (.branch false t152757 [(2,t152758),(5,t152759),(8,t152760)])
theorem t113086_ok : checkTreeNode 12 85 11 [3,1,0,10,6,0,5,8,0,7,2] [] [] t113086 = true := by
  dsimp only [t113086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152757_ok,t152758_ok,t152759_ok,t152760_ok]
  decide +kernel
def t113085 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t113085_ok : checkTreeNode 12 85 11 [3,1,10,0,6,0,5,8,0,7,2] [] [] t113085 = true := by
  decide +kernel
def t113084 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113084_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,5,8,0,7,2] [10] [] t113084 = true := by
  decide +kernel
def t113083 : CertTree := (.conflictDup 4 7 8 11)
theorem t113083_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,0,10,7,2] [] [] t113083 = true := by
  decide +kernel
def t113082 : CertTree := (.branch false t152753 [(2,t152754),(3,t152755),(8,t152756)])
theorem t113082_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,10,0,7,2] [] [] t113082 = true := by
  dsimp only [t113082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152753_ok,t152754_ok,t152755_ok,t152756_ok]
  decide +kernel
def t113081 : CertTree := (.branch false t152749 [(2,t152750),(7,t152751),(8,t152752)])
theorem t113081_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,5,0,0,7,2] [] [] t113081 = true := by
  dsimp only [t113081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152749_ok,t152750_ok,t152751_ok,t152752_ok]
  decide +kernel
def t113080 : CertTree := (.conflictDup 0 3 4 6)
theorem t113080_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,5,0,0,7,2] [] [] t113080 = true := by
  decide +kernel
def t113079 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113079_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,0,0,7,2] [10] [] t113079 = true := by
  decide +kernel
def t113078 : CertTree := (.branch false t152745 [(2,t152746),(5,t152747),(7,t152748)])
theorem t113078_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,5,0,10,7,2] [] [] t113078 = true := by
  dsimp only [t113078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152745_ok,t152746_ok,t152747_ok,t152748_ok]
  decide +kernel
def t113077 : CertTree := (.branch false t152741 [(2,t152742),(5,t152743),(8,t152744)])
theorem t113077_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,5,10,0,7,2] [] [] t113077 = true := by
  dsimp only [t113077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152741_ok,t152742_ok,t152743_ok,t152744_ok]
  decide +kernel
def t113076 : CertTree := (.branch false t152737 [(2,t152738),(7,t152739),(8,t152740)])
theorem t113076_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,5,0,0,7,2] [] [] t113076 = true := by
  dsimp only [t113076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152737_ok,t152738_ok,t152739_ok,t152740_ok]
  decide +kernel
def t113075 : CertTree := (.conflictDup 0 3 3 5)
theorem t113075_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,5,0,0,7,2] [] [] t113075 = true := by
  decide +kernel
def t113074 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113074_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,5,0,0,7,2] [10] [] t113074 = true := by
  decide +kernel
def t113073 : CertTree := (.branch false t152733 [(2,t152734),(3,t152735),(5,t152736)])
theorem t113073_ok : checkTreeNode 12 85 11 [3,1,0,0,6,0,5,9,7,8,2] [] [] t113073 = true := by
  dsimp only [t113073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152733_ok,t152734_ok,t152735_ok,t152736_ok]
  decide +kernel
def t113072 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t113072_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,10,7,9,2] [] [] t113072 = true := by
  decide +kernel
def t113071 : CertTree := (.conflictDup 3 5 8 10)
theorem t113071_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,5,0,7,9,2] [] [] t113071 = true := by
  decide +kernel
def t113070 : CertTree := (.conflictDup 1 3 9 11)
theorem t113070_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,5,0,7,9,2] [] [] t113070 = true := by
  decide +kernel
def t113069 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113069_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,0,7,9,2] [10] [] t113069 = true := by
  decide +kernel
def t113068 : CertTree := (.conflictDup 4 7 8 11)
theorem t113068_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,5,0,7,10,2] [] [] t113068 = true := by
  decide +kernel
def t113067 : CertTree := (.conflictDup 3 5 6 8)
theorem t113067_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,5,10,7,0,2] [] [] t113067 = true := by
  decide +kernel
def t113066 : CertTree := (.conflictDup 2 4 4 7)
theorem t113066_ok : checkTreeNode 12 85 11 [3,1,10,9,6,8,5,0,7,0,2] [] [] t113066 = true := by
  decide +kernel
def t113065 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113065_ok : checkTreeNode 12 85 11 [3,1,0,9,6,8,5,0,7,0,2] [10] [] t113065 = true := by
  decide +kernel
def t113064 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t113064_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,5,10,7,9,2] [] [] t113064 = true := by
  decide +kernel
def t113063 : CertTree := (.conflictDup 4 6 8 10)
theorem t113063_ok : checkTreeNode 12 85 11 [3,1,0,8,6,10,5,0,7,9,2] [] [] t113063 = true := by
  decide +kernel
def t113062 : CertTree := (.conflictDup 1 3 9 11)
theorem t113062_ok : checkTreeNode 12 85 11 [3,1,10,8,6,0,5,0,7,9,2] [] [] t113062 = true := by
  decide +kernel
def t113061 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113061_ok : checkTreeNode 12 85 11 [3,1,0,8,6,0,5,0,7,9,2] [10] [] t113061 = true := by
  decide +kernel
def t113060 : CertTree := (.conflictDup 0 3 9 11)
theorem t113060_ok : checkTreeNode 12 85 11 [3,1,8,0,6,0,5,0,7,10,2] [] [] t113060 = true := by
  decide +kernel
def t113059 : CertTree := (.branch false t152729 [(3,t152730),(5,t152731),(9,t152732)])
theorem t113059_ok : checkTreeNode 12 85 11 [3,1,8,0,6,0,5,10,7,0,2] [] [] t113059 = true := by
  dsimp only [t113059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152729_ok,t152730_ok,t152731_ok,t152732_ok]
  decide +kernel
def t113058 : CertTree := (.branch false t152725 [(3,t152726),(7,t152727),(9,t152728)])
theorem t113058_ok : checkTreeNode 12 85 11 [3,1,8,0,6,10,5,0,7,0,2] [] [] t113058 = true := by
  dsimp only [t113058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152725_ok,t152726_ok,t152727_ok,t152728_ok]
  decide +kernel
def t113057 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t113057_ok : checkTreeNode 12 85 11 [3,1,8,10,6,0,5,0,7,0,2] [] [] t113057 = true := by
  decide +kernel
def t113056 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t113056_ok : checkTreeNode 12 85 11 [3,1,8,0,6,0,5,0,7,0,2] [10] [] t113056 = true := by
  decide +kernel
def t113055 : CertTree := (.branch false t152721 [(2,t152722),(3,t152723),(8,t152724)])
theorem t113055_ok : checkTreeNode 12 85 11 [3,1,0,0,6,9,5,7,0,8,2] [] [] t113055 = true := by
  dsimp only [t113055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152721_ok,t152722_ok,t152723_ok,t152724_ok]
  decide +kernel
def t113054 : CertTree := (.branch false t152717 [(2,t152718),(5,t152719),(8,t152720)])
theorem t113054_ok : checkTreeNode 12 85 11 [3,1,0,9,6,0,5,7,0,8,2] [] [] t113054 = true := by
  dsimp only [t113054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152717_ok,t152718_ok,t152719_ok,t152720_ok]
  decide +kernel
def t113053 : CertTree := (.conflictDup 4 7 8 10)
theorem t113053_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,7,10,9,2] [] [] t113053 = true := by
  decide +kernel
def t113052 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t113052_ok : checkTreeNode 12 85 11 [3,1,0,10,6,8,5,7,0,9,2] [] [] t113052 = true := by
  decide +kernel
def t113051 : CertTree := (.conflictDup 1 3 9 11)
theorem t113051_ok : checkTreeNode 12 85 11 [3,1,10,0,6,8,5,7,0,9,2] [] [] t113051 = true := by
  decide +kernel
def t113050 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t113050_ok : checkTreeNode 12 85 11 [3,1,0,0,6,8,5,7,0,9,2] [10] [] t113050 = true := by
  decide +kernel
def t113049 : CertTree := (.branch false t152713 [(2,t152714),(3,t152715),(7,t152716)])
theorem t113049_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,5,0,9,8,2] [] [] t113049 = true := by
  dsimp only [t113049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152713_ok,t152714_ok,t152715_ok,t152716_ok]
  decide +kernel
def t113048 : CertTree := (.branch false t152709 [(2,t152710),(3,t152711),(8,t152712)])
theorem t113048_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,5,9,0,8,2] [] [] t113048 = true := by
  dsimp only [t113048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152709_ok,t152710_ok,t152711_ok,t152712_ok]
  decide +kernel
def t113047 : CertTree := (.branch false t152705 [(2,t152706),(7,t152707),(8,t152708)])
theorem t113047_ok : checkTreeNode 12 85 11 [3,1,0,9,6,7,5,0,0,8,2] [] [] t113047 = true := by
  dsimp only [t113047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152705_ok,t152706_ok,t152707_ok,t152708_ok]
  decide +kernel
def t113046 : CertTree := (.conflictDup 4 7 7 9)
theorem t113046_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,5,10,8,9,2] [] [] t113046 = true := by
  decide +kernel
def t113045 : CertTree := (.advance 9 11 t152704)
theorem t113045_ok : checkTreeNode 12 85 11 [3,1,0,10,6,7,5,0,8,9,2] [] [] t113045 = true := by
  dsimp only [t113045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152704_ok]
  decide +kernel
def t113044 : CertTree := (.conflictDup 1 3 9 11)
theorem t113044_ok : checkTreeNode 12 85 11 [3,1,10,0,6,7,5,0,8,9,2] [] [] t113044 = true := by
  decide +kernel
def t113043 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113043_ok : checkTreeNode 12 85 11 [3,1,0,0,6,7,5,0,8,9,2] [10] [] t113043 = true := by
  decide +kernel
def t113042 : CertTree := (.conflictDup 5 7 9 11)
theorem t113042_ok : checkTreeNode 12 85 11 [3,1,0,9,6,7,5,0,8,10,2] [] [] t113042 = true := by
  decide +kernel
def t113041 : CertTree := (.conflictDup 4 7 7 9)
theorem t113041_ok : checkTreeNode 12 85 11 [3,1,0,9,6,7,5,10,8,0,2] [] [] t113041 = true := by
  decide +kernel
def t113040 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t113040_ok : checkTreeNode 12 85 11 [3,1,10,9,6,7,5,0,8,0,2] [] [] t113040 = true := by
  decide +kernel
def t113039 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113039_ok : checkTreeNode 12 85 11 [3,1,0,9,6,7,5,0,8,0,2] [10] [] t113039 = true := by
  decide +kernel
def t113038 : CertTree := (.conflictDup 3 6 8 11)
theorem t113038_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,5,0,10,9,2] [] [] t113038 = true := by
  decide +kernel
def t113037 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t113037_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,5,10,0,9,2] [] [] t113037 = true := by
  decide +kernel
def t113036 : CertTree := (.conflictDup 1 3 9 11)
theorem t113036_ok : checkTreeNode 12 85 11 [3,1,10,8,6,7,5,0,0,9,2] [] [] t113036 = true := by
  decide +kernel
def t113035 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t113035_ok : checkTreeNode 12 85 11 [3,1,0,8,6,7,5,0,0,9,2] [10] [] t113035 = true := by
  decide +kernel
def t74343 : CertTree := (.branch false t113089 [(2,t113090),(3,t113091),(5,t113092),(7,t113093)])
theorem t74343_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,5,0,8,7,2] [] [] t74343 = true := by
  dsimp only [t74343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113089_ok,t113090_ok,t113091_ok,t113092_ok,t113093_ok]
  decide +kernel
def t74342 : CertTree := (.branch false t113084 [(2,t113085),(3,t113086),(5,t113087),(8,t113088)])
theorem t74342_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,5,8,0,7,2] [] [] t74342 = true := by
  dsimp only [t74342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113084_ok,t113085_ok,t113086_ok,t113087_ok,t113088_ok]
  decide +kernel
def t74341 : CertTree := (.branch false t113079 [(2,t113080),(3,t113081),(7,t113082),(8,t113083)])
theorem t74341_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,0,0,7,2] [] [] t74341 = true := by
  dsimp only [t74341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113079_ok,t113080_ok,t113081_ok,t113082_ok,t113083_ok]
  decide +kernel
def t74340 : CertTree := (.branch false t113074 [(2,t113075),(5,t113076),(7,t113077),(8,t113078)])
theorem t74340_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,5,0,0,7,2] [] [] t74340 = true := by
  dsimp only [t74340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113074_ok,t113075_ok,t113076_ok,t113077_ok,t113078_ok]
  decide +kernel
def t74339 : CertTree := (.advance 9 11 t113073)
theorem t74339_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,5,9,7,8,2] [] [] t74339 = true := by
  dsimp only [t74339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113073_ok]
  decide +kernel
def t74338 : CertTree := (.conflictDup 4 6 8 10)
theorem t74338_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,5,0,7,8,2] [] [] t74338 = true := by
  decide +kernel
def t74337 : CertTree := (.conflictDup 3 5 8 10)
theorem t74337_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,5,0,7,8,2] [] [] t74337 = true := by
  decide +kernel
def t74336 : CertTree := (.conflictDup 1 3 9 11)
theorem t74336_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,5,0,7,8,2] [] [] t74336 = true := by
  decide +kernel
def t74335 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t74335_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,5,0,7,8,2] [9] [] t74335 = true := by
  decide +kernel
def t74334 : CertTree := (.branch false t113069 [(2,t113070),(3,t113071),(7,t113072)])
theorem t74334_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,0,7,9,2] [] [] t74334 = true := by
  dsimp only [t74334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113069_ok,t113070_ok,t113071_ok,t113072_ok]
  decide +kernel
def t74333 : CertTree := (.conflictDup 4 6 6 8)
theorem t74333_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,9,7,0,2] [] [] t74333 = true := by
  decide +kernel
def t74332 : CertTree := (.branch false t113065 [(2,t113066),(7,t113067),(9,t113068)])
theorem t74332_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,5,0,7,0,2] [] [] t74332 = true := by
  dsimp only [t74332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113065_ok,t113066_ok,t113067_ok,t113068_ok]
  decide +kernel
def t74331 : CertTree := (.conflictDup 0 3 5 7)
theorem t74331_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,5,0,7,0,2] [] [] t74331 = true := by
  decide +kernel
def t74330 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74330_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,0,7,0,2] [9] [] t74330 = true := by
  decide +kernel
def t74329 : CertTree := (.branch false t113061 [(2,t113062),(5,t113063),(7,t113064)])
theorem t74329_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,5,0,7,9,2] [] [] t74329 = true := by
  dsimp only [t74329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113061_ok,t113062_ok,t113063_ok,t113064_ok]
  decide +kernel
def t74328 : CertTree := (.conflictDup 3 5 6 8)
theorem t74328_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,5,9,7,0,2] [] [] t74328 = true := by
  decide +kernel
def t74327 : CertTree := (.conflictDup 3 5 5 7)
theorem t74327_ok : checkTreeNode 12 85 10 [3,1,0,8,6,9,5,0,7,0,2] [] [] t74327 = true := by
  decide +kernel
def t74326 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74326_ok : checkTreeNode 12 85 10 [3,1,9,8,6,0,5,0,7,0,2] [] [] t74326 = true := by
  decide +kernel
def t74325 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74325_ok : checkTreeNode 12 85 10 [3,1,0,8,6,0,5,0,7,0,2] [9] [] t74325 = true := by
  decide +kernel
def t74324 : CertTree := (.branch false t113056 [(3,t113057),(5,t113058),(7,t113059),(9,t113060)])
theorem t74324_ok : checkTreeNode 12 85 10 [3,1,8,0,6,0,5,0,7,0,2] [] [] t74324 = true := by
  dsimp only [t74324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113056_ok,t113057_ok,t113058_ok,t113059_ok,t113060_ok]
  decide +kernel
def t74323 : CertTree := (.dual 8 [(1,p 0x990628d2c518820c2)] [])
theorem t74323_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,5,7,9,8,2] [] [] t74323 = true := by
  decide +kernel
def t74322 : CertTree := (.advance 9 11 t113055)
theorem t74322_ok : checkTreeNode 12 85 10 [3,1,0,0,6,9,5,7,0,8,2] [] [] t74322 = true := by
  dsimp only [t74322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113055_ok]
  decide +kernel
def t74321 : CertTree := (.advance 9 11 t113054)
theorem t74321_ok : checkTreeNode 12 85 10 [3,1,0,9,6,0,5,7,0,8,2] [] [] t74321 = true := by
  dsimp only [t74321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113054_ok]
  decide +kernel
def t74320 : CertTree := (.conflictDup 1 3 9 11)
theorem t74320_ok : checkTreeNode 12 85 10 [3,1,9,0,6,0,5,7,0,8,2] [] [] t74320 = true := by
  decide +kernel
def t74319 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t74319_ok : checkTreeNode 12 85 10 [3,1,0,0,6,0,5,7,0,8,2] [9] [] t74319 = true := by
  decide +kernel
def t74318 : CertTree := (.branch false t113050 [(2,t113051),(3,t113052),(8,t113053)])
theorem t74318_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,7,0,9,2] [] [] t74318 = true := by
  dsimp only [t74318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113050_ok,t113051_ok,t113052_ok,t113053_ok]
  decide +kernel
def t74317 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74317_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,7,9,0,2] [] [] t74317 = true := by
  decide +kernel
def t74316 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74316_ok : checkTreeNode 12 85 10 [3,1,0,9,6,8,5,7,0,0,2] [] [] t74316 = true := by
  decide +kernel
def t74315 : CertTree := (.conflictDup 0 3 5 7)
theorem t74315_ok : checkTreeNode 12 85 10 [3,1,9,0,6,8,5,7,0,0,2] [] [] t74315 = true := by
  decide +kernel
def t74314 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74314_ok : checkTreeNode 12 85 10 [3,1,0,0,6,8,5,7,0,0,2] [9] [] t74314 = true := by
  decide +kernel
def t74313 : CertTree := (.advance 9 11 t113049)
theorem t74313_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,5,0,9,8,2] [] [] t74313 = true := by
  dsimp only [t74313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113049_ok]
  decide +kernel
def t74312 : CertTree := (.advance 9 11 t113048)
theorem t74312_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,5,9,0,8,2] [] [] t74312 = true := by
  dsimp only [t74312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113048_ok]
  decide +kernel
def t74311 : CertTree := (.advance 9 11 t113047)
theorem t74311_ok : checkTreeNode 12 85 10 [3,1,0,9,6,7,5,0,0,8,2] [] [] t74311 = true := by
  dsimp only [t74311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113047_ok]
  decide +kernel
def t74310 : CertTree := (.conflictDup 1 3 9 11)
theorem t74310_ok : checkTreeNode 12 85 10 [3,1,9,0,6,7,5,0,0,8,2] [] [] t74310 = true := by
  decide +kernel
def t74309 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t74309_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,5,0,0,8,2] [9] [] t74309 = true := by
  decide +kernel
def t74308 : CertTree := (.branch false t113043 [(2,t113044),(3,t113045),(7,t113046)])
theorem t74308_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,5,0,8,9,2] [] [] t74308 = true := by
  dsimp only [t74308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113043_ok,t113044_ok,t113045_ok,t113046_ok]
  decide +kernel
def t74307 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74307_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,5,9,8,0,2] [] [] t74307 = true := by
  decide +kernel
def t74306 : CertTree := (.branch false t113039 [(2,t113040),(7,t113041),(9,t113042)])
theorem t74306_ok : checkTreeNode 12 85 10 [3,1,0,9,6,7,5,0,8,0,2] [] [] t74306 = true := by
  dsimp only [t74306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113039_ok,t113040_ok,t113041_ok,t113042_ok]
  decide +kernel
def t74305 : CertTree := (.conflictDup 0 3 4 6)
theorem t74305_ok : checkTreeNode 12 85 10 [3,1,9,0,6,7,5,0,8,0,2] [] [] t74305 = true := by
  decide +kernel
def t74304 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74304_ok : checkTreeNode 12 85 10 [3,1,0,0,6,7,5,0,8,0,2] [9] [] t74304 = true := by
  decide +kernel
def t74303 : CertTree := (.branch false t113035 [(2,t113036),(7,t113037),(8,t113038)])
theorem t74303_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,5,0,0,9,2] [] [] t74303 = true := by
  dsimp only [t74303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113035_ok,t113036_ok,t113037_ok,t113038_ok]
  decide +kernel
def t74302 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t74302_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,5,0,9,0,2] [] [] t74302 = true := by
  decide +kernel
def t74301 : CertTree := (.conflictDup 3 5 6 8)
theorem t74301_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,5,9,0,0,2] [] [] t74301 = true := by
  decide +kernel
def t74300 : CertTree := (.conflictDup 1 4 4 7)
theorem t74300_ok : checkTreeNode 12 85 10 [3,1,9,8,6,7,5,0,0,0,2] [] [] t74300 = true := by
  decide +kernel
def t74299 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t74299_ok : checkTreeNode 12 85 10 [3,1,0,8,6,7,5,0,0,0,2] [9] [] t74299 = true := by
  decide +kernel
def t40018 : CertTree := (.advance 9 11 t74343)
theorem t40018_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,0,8,7,2] [] [] t40018 = true := by
  dsimp only [t40018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74343_ok]
  decide +kernel
def t40017 : CertTree := (.advance 9 11 t74342)
theorem t40017_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,8,0,7,2] [] [] t40017 = true := by
  dsimp only [t40017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74342_ok]
  decide +kernel
def t40016 : CertTree := (.advance 9 11 t74341)
theorem t40016_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,5,0,0,7,2] [] [] t40016 = true := by
  dsimp only [t40016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74341_ok]
  decide +kernel
def t40015 : CertTree := (.advance 9 11 t74340)
theorem t40015_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,5,0,0,7,2] [] [] t40015 = true := by
  dsimp only [t40015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74340_ok]
  decide +kernel
def t40014 : CertTree := (.conflictDup 1 3 9 11)
theorem t40014_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,5,0,0,7,2] [] [] t40014 = true := by
  decide +kernel
def t40013 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t40013_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,0,0,7,2] [8] [] t40013 = true := by
  decide +kernel
def t40012 : CertTree := (.branch false t74335 [(2,t74336),(3,t74337),(5,t74338),(7,t74339)])
theorem t40012_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,0,7,8,2] [] [] t40012 = true := by
  dsimp only [t40012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74335_ok,t74336_ok,t74337_ok,t74338_ok,t74339_ok]
  decide +kernel
def t40011 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40011_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,8,7,0,2] [] [] t40011 = true := by
  decide +kernel
def t40010 : CertTree := (.branch false t74330 [(2,t74331),(3,t74332),(7,t74333),(9,t74334)])
theorem t40010_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,5,0,7,0,2] [] [] t40010 = true := by
  dsimp only [t40010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74330_ok,t74331_ok,t74332_ok,t74333_ok,t74334_ok]
  decide +kernel
def t40009 : CertTree := (.branch false t74325 [(2,t74326),(5,t74327),(7,t74328),(9,t74329)])
theorem t40009_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,5,0,7,0,2] [] [] t40009 = true := by
  dsimp only [t40009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74325_ok,t74326_ok,t74327_ok,t74328_ok,t74329_ok]
  decide +kernel
def t40008 : CertTree := (.advance 1 3 t74324)
theorem t40008_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,5,0,7,0,2] [] [] t40008 = true := by
  dsimp only [t40008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74324_ok]
  decide +kernel
def t40007 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40007_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,0,7,0,2] [8] [] t40007 = true := by
  decide +kernel
def t40006 : CertTree := (.branch false t74319 [(2,t74320),(3,t74321),(5,t74322),(8,t74323)])
theorem t40006_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,7,0,8,2] [] [] t40006 = true := by
  dsimp only [t40006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74319_ok,t74320_ok,t74321_ok,t74322_ok,t74323_ok]
  decide +kernel
def t40005 : CertTree := (.dual 10001 [(476,p 0x172d4916a40b51c992628f2c518828c2),(476,p 0x172d4916a40b51c990628d2c518828c2),(477,p 0xb96a48a52078c628b1c318818c2)] [])
theorem t40005_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,7,8,0,2] [] [] t40005 = true := by
  decide +kernel
def t40004 : CertTree := (.branch false t74314 [(2,t74315),(3,t74316),(8,t74317),(9,t74318)])
theorem t40004_ok : checkTreeNode 12 85 9 [3,1,0,0,6,8,5,7,0,0,2] [] [] t40004 = true := by
  dsimp only [t40004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74314_ok,t74315_ok,t74316_ok,t74317_ok,t74318_ok]
  decide +kernel
def t40003 : CertTree := (.dual 10000 [(635,p 0x175cb4a05a4e4c831441882c518828c2),(159,p 0x175cb4a05a4e44831439882c518828c2),(158,p 0x175cb4a04a4e44831439882c518828c2),(159,p 0x175cb4a04a4e44731439882c518828c2)] [])
theorem t40003_ok : checkTreeNode 12 85 9 [3,1,0,8,6,0,5,7,0,0,2] [] [] t40003 = true := by
  decide +kernel
def t40002 : CertTree := (.conflictDup 0 3 6 8)
theorem t40002_ok : checkTreeNode 12 85 9 [3,1,8,0,6,0,5,7,0,0,2] [] [] t40002 = true := by
  decide +kernel
def t40001 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40001_ok : checkTreeNode 12 85 9 [3,1,0,0,6,0,5,7,0,0,2] [8] [] t40001 = true := by
  decide +kernel
def t40000 : CertTree := (.branch false t74309 [(2,t74310),(3,t74311),(7,t74312),(8,t74313)])
theorem t40000_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,5,0,0,8,2] [] [] t40000 = true := by
  dsimp only [t40000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74309_ok,t74310_ok,t74311_ok,t74312_ok,t74313_ok]
  decide +kernel
def t39999 : CertTree := (.branch false t74304 [(2,t74305),(3,t74306),(7,t74307),(9,t74308)])
theorem t39999_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,5,0,8,0,2] [] [] t39999 = true := by
  dsimp only [t39999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74304_ok,t74305_ok,t74306_ok,t74307_ok,t74308_ok]
  decide +kernel
def t39998 : CertTree := (.conflictDup 4 6 6 8)
theorem t39998_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,5,8,0,0,2] [] [] t39998 = true := by
  decide +kernel
def t39997 : CertTree := (.branch false t74299 [(2,t74300),(7,t74301),(8,t74302),(9,t74303)])
theorem t39997_ok : checkTreeNode 12 85 9 [3,1,0,8,6,7,5,0,0,0,2] [] [] t39997 = true := by
  dsimp only [t39997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74299_ok,t74300_ok,t74301_ok,t74302_ok,t74303_ok]
  decide +kernel
def t39996 : CertTree := (.conflictDup 0 3 5 7)
theorem t39996_ok : checkTreeNode 12 85 9 [3,1,8,0,6,7,5,0,0,0,2] [] [] t39996 = true := by
  decide +kernel
def t39995 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t39995_ok : checkTreeNode 12 85 9 [3,1,0,0,6,7,5,0,0,0,2] [8] [] t39995 = true := by
  decide +kernel
def t19771 : CertTree := (.conflictDup 1 3 9 11)
theorem t19771_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,5,0,0,6,2] [] [] t19771 = true := by
  decide +kernel
def t19770 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19770_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,0,0,6,2] [7] [] t19770 = true := by
  decide +kernel
def t19748 : CertTree := (.branch false t40013 [(2,t40014),(3,t40015),(5,t40016),(7,t40017),(8,t40018)])
theorem t19748_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,5,0,0,7,2] [] [] t19748 = true := by
  dsimp only [t19748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40013_ok,t40014_ok,t40015_ok,t40016_ok,t40017_ok,t40018_ok]
  decide +kernel
def t19747 : CertTree := (.branch false t40007 [(2,t40008),(3,t40009),(5,t40010),(7,t40011),(9,t40012)])
theorem t19747_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,5,0,7,0,2] [] [] t19747 = true := by
  dsimp only [t19747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40007_ok,t40008_ok,t40009_ok,t40010_ok,t40011_ok,t40012_ok]
  decide +kernel
def t19746 : CertTree := (.branch false t40001 [(2,t40002),(3,t40003),(5,t40004),(8,t40005),(9,t40006)])
theorem t19746_ok : checkTreeNode 12 85 8 [3,1,0,0,6,0,5,7,0,0,2] [] [] t19746 = true := by
  dsimp only [t19746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40001_ok,t40002_ok,t40003_ok,t40004_ok,t40005_ok,t40006_ok]
  decide +kernel
def t19745 : CertTree := (.branch false t39995 [(2,t39996),(3,t39997),(7,t39998),(8,t39999),(9,t40000)])
theorem t19745_ok : checkTreeNode 12 85 8 [3,1,0,0,6,7,5,0,0,0,2] [] [] t19745 = true := by
  dsimp only [t19745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39995_ok,t39996_ok,t39997_ok,t39998_ok,t39999_ok,t40000_ok]
  decide +kernel
end Pure12L85
