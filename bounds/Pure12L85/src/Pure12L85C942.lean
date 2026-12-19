import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203974 : CertTree := (.conflictDup 3 5 8 11)
theorem t203974_ok : checkTreeNode 12 85 15 [1,6,11,9,10,13,8,4,14,2,3] [] [] t203974 = true := by
  decide +kernel
def t203973 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203973_ok : checkTreeNode 12 85 15 [1,6,11,9,10,13,8,4,0,2,3] [14] [] t203973 = true := by
  decide +kernel
def t203972 : CertTree := (.conflictDup 0 3 8 10)
theorem t203972_ok : checkTreeNode 12 85 15 [1,6,9,11,13,10,8,4,14,2,3] [] [] t203972 = true := by
  decide +kernel
def t203971 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t203971_ok : checkTreeNode 12 85 15 [1,6,9,11,13,10,8,4,0,2,3] [14] [] t203971 = true := by
  decide +kernel
def t192035 : CertTree := (.conflictDup 5 7 8 11)
theorem t192035_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,8,4,13,2,3] [] [] t192035 = true := by
  decide +kernel
def t192034 : CertTree := (.conflictDup 0 4 4 8)
theorem t192034_ok : checkTreeNode 12 85 14 [1,6,13,11,9,10,8,4,0,2,3] [] [] t192034 = true := by
  decide +kernel
def t192033 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192033_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,8,4,0,2,3] [13] [] t192033 = true := by
  decide +kernel
def t192032 : CertTree := (.conflictDup 0 3 8 11)
theorem t192032_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,8,4,13,2,3] [] [] t192032 = true := by
  decide +kernel
def t192031 : CertTree := (.conflictDup 2 4 5 7)
theorem t192031_ok : checkTreeNode 12 85 14 [1,6,11,10,9,13,8,4,0,2,3] [] [] t192031 = true := by
  decide +kernel
def t192030 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192030_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,8,4,0,2,3] [13] [] t192030 = true := by
  decide +kernel
def t192029 : CertTree := (.conflictDup 5 7 7 10)
theorem t192029_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,8,4,13,2,3] [] [] t192029 = true := by
  decide +kernel
def t192028 : CertTree := (.conflictDup 2 4 5 8)
theorem t192028_ok : checkTreeNode 12 85 14 [1,6,10,13,9,11,8,4,0,2,3] [] [] t192028 = true := by
  decide +kernel
def t192027 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192027_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,8,4,0,2,3] [13] [] t192027 = true := by
  decide +kernel
def t192026 : CertTree := (.conflictDup 0 3 7 9)
theorem t192026_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,8,4,13,2,3] [] [] t192026 = true := by
  decide +kernel
def t192025 : CertTree := (.conflictDup 2 4 5 7)
theorem t192025_ok : checkTreeNode 12 85 14 [1,6,10,11,9,13,8,4,0,2,3] [] [] t192025 = true := by
  decide +kernel
def t192024 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192024_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,8,4,0,2,3] [13] [] t192024 = true := by
  decide +kernel
def t192023 : CertTree := (.conflictDup 5 7 8 11)
theorem t192023_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,8,4,13,2,3] [] [] t192023 = true := by
  decide +kernel
def t192022 : CertTree := (.conflictDup 2 4 5 8)
theorem t192022_ok : checkTreeNode 12 85 14 [1,6,13,9,11,10,8,4,0,2,3] [] [] t192022 = true := by
  decide +kernel
def t192021 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192021_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,8,4,0,2,3] [13] [] t192021 = true := by
  decide +kernel
def t192020 : CertTree := (.conflictDup 0 3 8 11)
theorem t192020_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,8,4,13,2,3] [] [] t192020 = true := by
  decide +kernel
def t192019 : CertTree := (.branch false t203973 [(8,t203974)])
theorem t192019_ok : checkTreeNode 12 85 14 [1,6,11,9,10,13,8,4,0,2,3] [] [] t192019 = true := by
  dsimp only [t192019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203973_ok,t203974_ok]
  decide +kernel
def t192018 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192018_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,8,4,0,2,3] [13] [] t192018 = true := by
  decide +kernel
def t192017 : CertTree := (.conflictDup 2 4 7 10)
theorem t192017_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,8,4,13,2,3] [] [] t192017 = true := by
  decide +kernel
def t192016 : CertTree := (.conflictDup 1 4 5 8)
theorem t192016_ok : checkTreeNode 12 85 14 [1,6,10,9,11,13,8,4,0,2,3] [] [] t192016 = true := by
  decide +kernel
def t192015 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192015_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,8,4,0,2,3] [13] [] t192015 = true := by
  decide +kernel
def t192014 : CertTree := (.conflictDup 5 7 8 11)
theorem t192014_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,8,4,13,2,3] [] [] t192014 = true := by
  decide +kernel
def t192013 : CertTree := (.conflictDup 2 4 5 8)
theorem t192013_ok : checkTreeNode 12 85 14 [1,6,9,13,11,10,8,4,0,2,3] [] [] t192013 = true := by
  decide +kernel
def t192012 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192012_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,8,4,0,2,3] [13] [] t192012 = true := by
  decide +kernel
def t192011 : CertTree := (.conflictDup 5 7 8 11)
theorem t192011_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,8,4,13,2,3] [] [] t192011 = true := by
  decide +kernel
def t192010 : CertTree := (.branch false t203971 [(8,t203972)])
theorem t192010_ok : checkTreeNode 12 85 14 [1,6,9,11,13,10,8,4,0,2,3] [] [] t192010 = true := by
  dsimp only [t192010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203971_ok,t203972_ok]
  decide +kernel
def t192009 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t192009_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,8,4,0,2,3] [13] [] t192009 = true := by
  decide +kernel
def t192008 : CertTree := (.conflictDup 1 3 8 10)
theorem t192008_ok : checkTreeNode 12 85 14 [1,6,9,0,10,11,8,4,13,2,3] [] [] t192008 = true := by
  decide +kernel
def t192007 : CertTree := (.conflictDup 3 5 5 8)
theorem t192007_ok : checkTreeNode 12 85 14 [1,6,9,13,10,11,8,4,0,2,3] [] [] t192007 = true := by
  decide +kernel
def t192006 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t192006_ok : checkTreeNode 12 85 14 [1,6,9,0,10,11,8,4,0,2,3] [13] [] t192006 = true := by
  decide +kernel
def t192005 : CertTree := (.conflictDup 1 3 8 10)
theorem t192005_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,8,4,13,2,3] [] [] t192005 = true := by
  decide +kernel
def t192004 : CertTree := (.conflictDup 3 5 5 7)
theorem t192004_ok : checkTreeNode 12 85 14 [1,6,9,11,10,13,8,4,0,2,3] [] [] t192004 = true := by
  decide +kernel
def t192003 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192003_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,8,4,0,2,3] [13] [] t192003 = true := by
  decide +kernel
def t192002 : CertTree := (.conflictDup 1 3 8 10)
theorem t192002_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,8,4,13,2,3] [] [] t192002 = true := by
  decide +kernel
def t192001 : CertTree := (.conflictDup 1 4 5 8)
theorem t192001_ok : checkTreeNode 12 85 14 [1,6,9,10,11,13,8,4,0,2,3] [] [] t192001 = true := by
  decide +kernel
def t192000 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t192000_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,8,4,0,2,3] [13] [] t192000 = true := by
  decide +kernel
def t191999 : CertTree := (.conflictDup 5 7 8 11)
theorem t191999_ok : checkTreeNode 12 85 14 [1,6,9,12,11,8,10,4,13,2,3] [] [] t191999 = true := by
  decide +kernel
def t191998 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t191998_ok : checkTreeNode 12 85 14 [1,6,9,12,11,8,10,4,0,2,3] [13] [] t191998 = true := by
  decide +kernel
def t167986 : CertTree := (.branch false t192033 [(2,t192034),(8,t192035)])
theorem t167986_ok : checkTreeNode 12 85 13 [1,6,0,11,9,10,8,4,0,2,3] [] [] t167986 = true := by
  dsimp only [t167986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192033_ok,t192034_ok,t192035_ok]
  decide +kernel
def t167985 : CertTree := (.branch false t192030 [(5,t192031),(8,t192032)])
theorem t167985_ok : checkTreeNode 12 85 13 [1,6,11,10,9,0,8,4,0,2,3] [] [] t167985 = true := by
  dsimp only [t167985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192030_ok,t192031_ok,t192032_ok]
  decide +kernel
def t167984 : CertTree := (.branch false t192027 [(3,t192028),(8,t192029)])
theorem t167984_ok : checkTreeNode 12 85 13 [1,6,10,0,9,11,8,4,0,2,3] [] [] t167984 = true := by
  dsimp only [t167984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192027_ok,t192028_ok,t192029_ok]
  decide +kernel
def t167983 : CertTree := (.branch false t192024 [(5,t192025),(8,t192026)])
theorem t167983_ok : checkTreeNode 12 85 13 [1,6,10,11,9,0,8,4,0,2,3] [] [] t167983 = true := by
  dsimp only [t167983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192024_ok,t192025_ok,t192026_ok]
  decide +kernel
def t167982 : CertTree := (.branch false t192021 [(2,t192022),(8,t192023)])
theorem t167982_ok : checkTreeNode 12 85 13 [1,6,0,9,11,10,8,4,0,2,3] [] [] t167982 = true := by
  dsimp only [t167982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192021_ok,t192022_ok,t192023_ok]
  decide +kernel
def t167981 : CertTree := (.branch false t192018 [(5,t192019),(8,t192020)])
theorem t167981_ok : checkTreeNode 12 85 13 [1,6,11,9,10,0,8,4,0,2,3] [] [] t167981 = true := by
  dsimp only [t167981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192018_ok,t192019_ok,t192020_ok]
  decide +kernel
def t167980 : CertTree := (.branch false t192015 [(5,t192016),(8,t192017)])
theorem t167980_ok : checkTreeNode 12 85 13 [1,6,10,9,11,0,8,4,0,2,3] [] [] t167980 = true := by
  dsimp only [t167980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192015_ok,t192016_ok,t192017_ok]
  decide +kernel
def t167979 : CertTree := (.branch false t192012 [(3,t192013),(8,t192014)])
theorem t167979_ok : checkTreeNode 12 85 13 [1,6,9,0,11,10,8,4,0,2,3] [] [] t167979 = true := by
  dsimp only [t167979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192012_ok,t192013_ok,t192014_ok]
  decide +kernel
def t167978 : CertTree := (.branch false t192009 [(4,t192010),(8,t192011)])
theorem t167978_ok : checkTreeNode 12 85 13 [1,6,9,11,0,10,8,4,0,2,3] [] [] t167978 = true := by
  dsimp only [t167978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192009_ok,t192010_ok,t192011_ok]
  decide +kernel
def t167977 : CertTree := (.branch false t192006 [(3,t192007),(8,t192008)])
theorem t167977_ok : checkTreeNode 12 85 13 [1,6,9,0,10,11,8,4,0,2,3] [] [] t167977 = true := by
  dsimp only [t167977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192006_ok,t192007_ok,t192008_ok]
  decide +kernel
def t167976 : CertTree := (.branch false t192003 [(5,t192004),(8,t192005)])
theorem t167976_ok : checkTreeNode 12 85 13 [1,6,9,11,10,0,8,4,0,2,3] [] [] t167976 = true := by
  dsimp only [t167976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192003_ok,t192004_ok,t192005_ok]
  decide +kernel
def t167975 : CertTree := (.branch false t192000 [(5,t192001),(8,t192002)])
theorem t167975_ok : checkTreeNode 12 85 13 [1,6,9,10,11,0,8,4,0,2,3] [] [] t167975 = true := by
  dsimp only [t167975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192000_ok,t192001_ok,t192002_ok]
  decide +kernel
def t167974 : CertTree := (.conflictDup 4 6 8 11)
theorem t167974_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,10,4,12,2,3] [] [] t167974 = true := by
  decide +kernel
def t167973 : CertTree := (.conflictDup 1 3 5 7)
theorem t167973_ok : checkTreeNode 12 85 13 [1,6,12,11,9,8,10,4,0,2,3] [] [] t167973 = true := by
  decide +kernel
def t167972 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167972_ok : checkTreeNode 12 85 13 [1,6,0,11,9,8,10,4,0,2,3] [12] [] t167972 = true := by
  decide +kernel
def t167971 : CertTree := (.conflictDup 6 8 8 10)
theorem t167971_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,10,4,12,2,3] [] [] t167971 = true := by
  decide +kernel
def t167970 : CertTree := (.conflictDup 1 3 5 7)
theorem t167970_ok : checkTreeNode 12 85 13 [1,6,12,9,11,8,10,4,0,2,3] [] [] t167970 = true := by
  decide +kernel
def t167969 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167969_ok : checkTreeNode 12 85 13 [1,6,0,9,11,8,10,4,0,2,3] [12] [] t167969 = true := by
  decide +kernel
def t167968 : CertTree := (.conflictDup 6 8 8 10)
theorem t167968_ok : checkTreeNode 12 85 13 [1,6,9,0,11,8,10,4,12,2,3] [] [] t167968 = true := by
  decide +kernel
def t167967 : CertTree := (.branch false t191998 [(8,t191999)])
theorem t167967_ok : checkTreeNode 12 85 13 [1,6,9,12,11,8,10,4,0,2,3] [] [] t167967 = true := by
  dsimp only [t167967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191998_ok,t191999_ok]
  decide +kernel
def t167966 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167966_ok : checkTreeNode 12 85 13 [1,6,9,0,11,8,10,4,0,2,3] [12] [] t167966 = true := by
  decide +kernel
def t167965 : CertTree := (.conflictDup 6 8 8 10)
theorem t167965_ok : checkTreeNode 12 85 13 [1,6,9,11,0,8,10,4,12,2,3] [] [] t167965 = true := by
  decide +kernel
def t167964 : CertTree := (.conflictDup 2 4 4 6)
theorem t167964_ok : checkTreeNode 12 85 13 [1,6,9,11,12,8,10,4,0,2,3] [] [] t167964 = true := by
  decide +kernel
def t167963 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t167963_ok : checkTreeNode 12 85 13 [1,6,9,11,0,8,10,4,0,2,3] [12] [] t167963 = true := by
  decide +kernel
def t167962 : CertTree := (.conflictDup 3 5 7 11)
theorem t167962_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,0,4,12,2,3] [] [] t167962 = true := by
  decide +kernel
def t167961 : CertTree := (.conflictDup 0 3 6 8)
theorem t167961_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,12,4,0,2,3] [] [] t167961 = true := by
  decide +kernel
def t167960 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167960_ok : checkTreeNode 12 85 13 [1,6,9,11,10,8,0,4,0,2,3] [12] [] t167960 = true := by
  decide +kernel
def t167959 : CertTree := (.conflictDup 3 5 7 10)
theorem t167959_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,9,4,12,2,3] [] [] t167959 = true := by
  decide +kernel
def t167958 : CertTree := (.conflictDup 1 4 4 7)
theorem t167958_ok : checkTreeNode 12 85 13 [1,6,12,10,8,11,9,4,0,2,3] [] [] t167958 = true := by
  decide +kernel
def t167957 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167957_ok : checkTreeNode 12 85 13 [1,6,0,10,8,11,9,4,0,2,3] [12] [] t167957 = true := by
  decide +kernel
def t167956 : CertTree := (.conflictDup 0 3 8 11)
theorem t167956_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,9,4,12,2,3] [] [] t167956 = true := by
  decide +kernel
def t167955 : CertTree := (.conflictDup 3 5 5 7)
theorem t167955_ok : checkTreeNode 12 85 13 [1,6,10,12,8,11,9,4,0,2,3] [] [] t167955 = true := by
  decide +kernel
def t167954 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167954_ok : checkTreeNode 12 85 13 [1,6,10,0,8,11,9,4,0,2,3] [12] [] t167954 = true := by
  decide +kernel
def t167953 : CertTree := (.conflictDup 0 3 8 11)
theorem t167953_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,9,4,12,2,3] [] [] t167953 = true := by
  decide +kernel
def t167952 : CertTree := (.conflictDup 2 4 5 7)
theorem t167952_ok : checkTreeNode 12 85 13 [1,6,10,11,8,12,9,4,0,2,3] [] [] t167952 = true := by
  decide +kernel
def t167951 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167951_ok : checkTreeNode 12 85 13 [1,6,10,11,8,0,9,4,0,2,3] [12] [] t167951 = true := by
  decide +kernel
def t167950 : CertTree := (.conflictDup 4 6 8 11)
theorem t167950_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,11,4,12,2,3] [] [] t167950 = true := by
  decide +kernel
def t167949 : CertTree := (.conflictDup 1 4 4 7)
theorem t167949_ok : checkTreeNode 12 85 13 [1,6,12,10,8,9,11,4,0,2,3] [] [] t167949 = true := by
  decide +kernel
def t167948 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167948_ok : checkTreeNode 12 85 13 [1,6,0,10,8,9,11,4,0,2,3] [12] [] t167948 = true := by
  decide +kernel
def t167947 : CertTree := (.conflictDup 3 5 8 11)
theorem t167947_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,10,4,12,2,3] [] [] t167947 = true := by
  decide +kernel
def t167946 : CertTree := (.conflictDup 2 4 5 7)
theorem t167946_ok : checkTreeNode 12 85 13 [1,6,12,9,8,11,10,4,0,2,3] [] [] t167946 = true := by
  decide +kernel
def t167945 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167945_ok : checkTreeNode 12 85 13 [1,6,0,9,8,11,10,4,0,2,3] [12] [] t167945 = true := by
  decide +kernel
def t167944 : CertTree := (.conflictDup 3 5 8 11)
theorem t167944_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,11,4,12,2,3] [] [] t167944 = true := by
  decide +kernel
def t167943 : CertTree := (.conflictDup 2 4 5 7)
theorem t167943_ok : checkTreeNode 12 85 13 [1,6,12,9,8,10,11,4,0,2,3] [] [] t167943 = true := by
  decide +kernel
def t167942 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t167942_ok : checkTreeNode 12 85 13 [1,6,0,9,8,10,11,4,0,2,3] [12] [] t167942 = true := by
  decide +kernel
def t167941 : CertTree := (.conflictDup 6 8 8 10)
theorem t167941_ok : checkTreeNode 12 85 13 [1,6,9,0,8,11,10,4,12,2,3] [] [] t167941 = true := by
  decide +kernel
def t167940 : CertTree := (.conflictDup 2 4 5 7)
theorem t167940_ok : checkTreeNode 12 85 13 [1,6,9,12,8,11,10,4,0,2,3] [] [] t167940 = true := by
  decide +kernel
def t167939 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t167939_ok : checkTreeNode 12 85 13 [1,6,9,0,8,11,10,4,0,2,3] [12] [] t167939 = true := by
  decide +kernel
def t167938 : CertTree := (.conflictDup 6 8 8 10)
theorem t167938_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,10,4,12,2,3] [] [] t167938 = true := by
  decide +kernel
def t167937 : CertTree := (.conflictDup 1 4 5 8)
theorem t167937_ok : checkTreeNode 12 85 13 [1,6,9,11,8,12,10,4,0,2,3] [] [] t167937 = true := by
  decide +kernel
def t167936 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t167936_ok : checkTreeNode 12 85 13 [1,6,9,11,8,0,10,4,0,2,3] [12] [] t167936 = true := by
  decide +kernel
def t167935 : CertTree := (.conflictDup 4 6 7 10)
theorem t167935_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,0,4,12,2,3] [] [] t167935 = true := by
  decide +kernel
def t167934 : CertTree := (.conflictDup 0 3 6 8)
theorem t167934_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,12,4,0,2,3] [] [] t167934 = true := by
  decide +kernel
def t167933 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t167933_ok : checkTreeNode 12 85 13 [1,6,9,11,8,10,0,4,0,2,3] [12] [] t167933 = true := by
  decide +kernel
def t132412 : CertTree := (.conflictDup 5 7 7 10)
theorem t132412_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,8,4,11,2,3] [] [] t132412 = true := by
  decide +kernel
def t132411 : CertTree := (.conflictDup 3 5 5 8)
theorem t132411_ok : checkTreeNode 12 85 12 [1,6,0,11,10,9,8,4,0,2,3] [] [] t132411 = true := by
  decide +kernel
def t132410 : CertTree := (.conflictDup 1 3 5 7)
theorem t132410_ok : checkTreeNode 12 85 12 [1,6,11,0,10,9,8,4,0,2,3] [] [] t132410 = true := by
  decide +kernel
def t132409 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132409_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,8,4,0,2,3] [11] [] t132409 = true := by
  decide +kernel
def t132408 : CertTree := (.conflictDup 5 7 7 10)
theorem t132408_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,8,4,11,2,3] [] [] t132408 = true := by
  decide +kernel
def t132407 : CertTree := (.conflictDup 3 5 5 8)
theorem t132407_ok : checkTreeNode 12 85 12 [1,6,0,10,11,9,8,4,0,2,3] [] [] t132407 = true := by
  decide +kernel
def t132406 : CertTree := (.conflictDup 2 4 5 8)
theorem t132406_ok : checkTreeNode 12 85 12 [1,6,11,10,0,9,8,4,0,2,3] [] [] t132406 = true := by
  decide +kernel
def t132405 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132405_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,8,4,0,2,3] [11] [] t132405 = true := by
  decide +kernel
def t132404 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t132404_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,8,4,11,2,3] [] [] t132404 = true := by
  decide +kernel
def t132403 : CertTree := (.advance 6 8 t167986)
theorem t132403_ok : checkTreeNode 12 85 12 [1,6,0,11,9,10,8,4,0,2,3] [] [] t132403 = true := by
  dsimp only [t132403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167986_ok]
  decide +kernel
def t132402 : CertTree := (.conflictDup 0 3 5 7)
theorem t132402_ok : checkTreeNode 12 85 12 [1,6,11,0,9,10,8,4,0,2,3] [] [] t132402 = true := by
  decide +kernel
def t132401 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132401_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,8,4,0,2,3] [11] [] t132401 = true := by
  decide +kernel
def t132400 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132400_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,8,4,11,2,3] [] [] t132400 = true := by
  decide +kernel
def t132399 : CertTree := (.conflictDup 3 5 5 7)
theorem t132399_ok : checkTreeNode 12 85 12 [1,6,0,10,9,11,8,4,0,2,3] [] [] t132399 = true := by
  decide +kernel
def t132398 : CertTree := (.advance 6 8 t167985)
theorem t132398_ok : checkTreeNode 12 85 12 [1,6,11,10,9,0,8,4,0,2,3] [] [] t132398 = true := by
  dsimp only [t132398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167985_ok]
  decide +kernel
def t132397 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132397_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,8,4,0,2,3] [11] [] t132397 = true := by
  decide +kernel
def t132396 : CertTree := (.conflictDup 1 3 8 11)
theorem t132396_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,8,4,11,2,3] [] [] t132396 = true := by
  decide +kernel
def t132395 : CertTree := (.advance 6 8 t167984)
theorem t132395_ok : checkTreeNode 12 85 12 [1,6,10,0,9,11,8,4,0,2,3] [] [] t132395 = true := by
  dsimp only [t132395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167984_ok]
  decide +kernel
def t132394 : CertTree := (.advance 6 8 t167983)
theorem t132394_ok : checkTreeNode 12 85 12 [1,6,10,11,9,0,8,4,0,2,3] [] [] t132394 = true := by
  dsimp only [t132394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167983_ok]
  decide +kernel
def t132393 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132393_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,8,4,0,2,3] [11] [] t132393 = true := by
  decide +kernel
def t132392 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132392_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,8,4,11,2,3] [] [] t132392 = true := by
  decide +kernel
def t132391 : CertTree := (.advance 6 8 t167982)
theorem t132391_ok : checkTreeNode 12 85 12 [1,6,0,9,11,10,8,4,0,2,3] [] [] t132391 = true := by
  dsimp only [t132391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167982_ok]
  decide +kernel
def t132390 : CertTree := (.conflictDup 0 3 5 7)
theorem t132390_ok : checkTreeNode 12 85 12 [1,6,11,9,0,10,8,4,0,2,3] [] [] t132390 = true := by
  decide +kernel
def t132389 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132389_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,8,4,0,2,3] [11] [] t132389 = true := by
  decide +kernel
def t132388 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t132388_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,8,4,11,2,3] [] [] t132388 = true := by
  decide +kernel
def t132387 : CertTree := (.conflictDup 3 5 5 7)
theorem t132387_ok : checkTreeNode 12 85 12 [1,6,0,9,10,11,8,4,0,2,3] [] [] t132387 = true := by
  decide +kernel
def t132386 : CertTree := (.advance 6 8 t167981)
theorem t132386_ok : checkTreeNode 12 85 12 [1,6,11,9,10,0,8,4,0,2,3] [] [] t132386 = true := by
  dsimp only [t132386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167981_ok]
  decide +kernel
def t132385 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132385_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,8,4,0,2,3] [11] [] t132385 = true := by
  decide +kernel
def t132384 : CertTree := (.conflictDup 1 3 8 11)
theorem t132384_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,8,4,11,2,3] [] [] t132384 = true := by
  decide +kernel
def t132383 : CertTree := (.conflictDup 2 4 5 7)
theorem t132383_ok : checkTreeNode 12 85 12 [1,6,10,9,0,11,8,4,0,2,3] [] [] t132383 = true := by
  decide +kernel
def t132382 : CertTree := (.advance 6 8 t167980)
theorem t132382_ok : checkTreeNode 12 85 12 [1,6,10,9,11,0,8,4,0,2,3] [] [] t132382 = true := by
  dsimp only [t132382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167980_ok]
  decide +kernel
def t132381 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132381_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,8,4,0,2,3] [11] [] t132381 = true := by
  decide +kernel
def t132380 : CertTree := (.conflictDup 0 3 8 11)
theorem t132380_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,8,4,11,2,3] [] [] t132380 = true := by
  decide +kernel
def t132379 : CertTree := (.advance 6 8 t167979)
theorem t132379_ok : checkTreeNode 12 85 12 [1,6,9,0,11,10,8,4,0,2,3] [] [] t132379 = true := by
  dsimp only [t132379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167979_ok]
  decide +kernel
def t132378 : CertTree := (.advance 6 8 t167978)
theorem t132378_ok : checkTreeNode 12 85 12 [1,6,9,11,0,10,8,4,0,2,3] [] [] t132378 = true := by
  dsimp only [t132378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167978_ok]
  decide +kernel
def t132377 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t132377_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,8,4,0,2,3] [11] [] t132377 = true := by
  decide +kernel
def t132376 : CertTree := (.conflictDup 0 3 8 11)
theorem t132376_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,8,4,11,2,3] [] [] t132376 = true := by
  decide +kernel
def t132375 : CertTree := (.advance 6 8 t167977)
theorem t132375_ok : checkTreeNode 12 85 12 [1,6,9,0,10,11,8,4,0,2,3] [] [] t132375 = true := by
  dsimp only [t132375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167977_ok]
  decide +kernel
def t132374 : CertTree := (.advance 6 8 t167976)
theorem t132374_ok : checkTreeNode 12 85 12 [1,6,9,11,10,0,8,4,0,2,3] [] [] t132374 = true := by
  dsimp only [t132374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167976_ok]
  decide +kernel
def t132373 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132373_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,8,4,0,2,3] [11] [] t132373 = true := by
  decide +kernel
def t132372 : CertTree := (.conflictDup 0 3 8 11)
theorem t132372_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,8,4,11,2,3] [] [] t132372 = true := by
  decide +kernel
def t132371 : CertTree := (.conflictDup 2 4 5 7)
theorem t132371_ok : checkTreeNode 12 85 12 [1,6,9,10,0,11,8,4,0,2,3] [] [] t132371 = true := by
  decide +kernel
def t132370 : CertTree := (.advance 6 8 t167975)
theorem t132370_ok : checkTreeNode 12 85 12 [1,6,9,10,11,0,8,4,0,2,3] [] [] t132370 = true := by
  dsimp only [t132370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167975_ok]
  decide +kernel
def t132369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t132369_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,8,4,0,2,3] [11] [] t132369 = true := by
  decide +kernel
def t132368 : CertTree := (.conflictDup 6 8 8 10)
theorem t132368_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,9,4,11,2,3] [] [] t132368 = true := by
  decide +kernel
def t132367 : CertTree := (.conflictDup 3 5 5 8)
theorem t132367_ok : checkTreeNode 12 85 12 [1,6,0,11,10,8,9,4,0,2,3] [] [] t132367 = true := by
  decide +kernel
def t132366 : CertTree := (.conflictDup 1 3 5 7)
theorem t132366_ok : checkTreeNode 12 85 12 [1,6,11,0,10,8,9,4,0,2,3] [] [] t132366 = true := by
  decide +kernel
def t132365 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132365_ok : checkTreeNode 12 85 12 [1,6,0,0,10,8,9,4,0,2,3] [11] [] t132365 = true := by
  decide +kernel
def t132364 : CertTree := (.conflictDup 6 8 8 10)
theorem t132364_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,9,4,11,2,3] [] [] t132364 = true := by
  decide +kernel
def t132363 : CertTree := (.conflictDup 3 5 5 8)
theorem t132363_ok : checkTreeNode 12 85 12 [1,6,0,10,11,8,9,4,0,2,3] [] [] t132363 = true := by
  decide +kernel
def t132362 : CertTree := (.conflictDup 2 4 5 8)
theorem t132362_ok : checkTreeNode 12 85 12 [1,6,11,10,0,8,9,4,0,2,3] [] [] t132362 = true := by
  decide +kernel
def t132361 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132361_ok : checkTreeNode 12 85 12 [1,6,0,10,0,8,9,4,0,2,3] [11] [] t132361 = true := by
  decide +kernel
def t132360 : CertTree := (.conflictDup 4 6 7 10)
theorem t132360_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,10,4,11,2,3] [] [] t132360 = true := by
  decide +kernel
def t132359 : CertTree := (.branch false t167972 [(2,t167973),(8,t167974)])
theorem t132359_ok : checkTreeNode 12 85 12 [1,6,0,11,9,8,10,4,0,2,3] [] [] t132359 = true := by
  dsimp only [t132359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167972_ok,t167973_ok,t167974_ok]
  decide +kernel
def t132358 : CertTree := (.conflictDup 0 3 5 7)
theorem t132358_ok : checkTreeNode 12 85 12 [1,6,11,0,9,8,10,4,0,2,3] [] [] t132358 = true := by
  decide +kernel
def t132357 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132357_ok : checkTreeNode 12 85 12 [1,6,0,0,9,8,10,4,0,2,3] [11] [] t132357 = true := by
  decide +kernel
def t132356 : CertTree := (.conflictDup 4 6 7 10)
theorem t132356_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,0,4,11,2,3] [] [] t132356 = true := by
  decide +kernel
def t132355 : CertTree := (.conflictDup 3 5 5 7)
theorem t132355_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,11,4,0,2,3] [] [] t132355 = true := by
  decide +kernel
def t132354 : CertTree := (.conflictDup 1 3 4 6)
theorem t132354_ok : checkTreeNode 12 85 12 [1,6,11,10,9,8,0,4,0,2,3] [] [] t132354 = true := by
  decide +kernel
def t132353 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132353_ok : checkTreeNode 12 85 12 [1,6,0,10,9,8,0,4,0,2,3] [11] [] t132353 = true := by
  decide +kernel
def t132352 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t132352_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,10,4,11,2,3] [] [] t132352 = true := by
  decide +kernel
def t132351 : CertTree := (.branch false t167969 [(2,t167970),(8,t167971)])
theorem t132351_ok : checkTreeNode 12 85 12 [1,6,0,9,11,8,10,4,0,2,3] [] [] t132351 = true := by
  dsimp only [t132351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167969_ok,t167970_ok,t167971_ok]
  decide +kernel
def t132350 : CertTree := (.conflictDup 0 3 5 7)
theorem t132350_ok : checkTreeNode 12 85 12 [1,6,11,9,0,8,10,4,0,2,3] [] [] t132350 = true := by
  decide +kernel
def t132349 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t132349_ok : checkTreeNode 12 85 12 [1,6,0,9,0,8,10,4,0,2,3] [11] [] t132349 = true := by
  decide +kernel
def t132348 : CertTree := (.dual 3 [(1,p 0x2239cc1c318818c2)] [])
theorem t132348_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,0,4,11,2,3] [] [] t132348 = true := by
  decide +kernel
def t132347 : CertTree := (.conflictDup 3 5 5 7)
theorem t132347_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,11,4,0,2,3] [] [] t132347 = true := by
  decide +kernel
def t132346 : CertTree := (.conflictDup 0 3 4 6)
theorem t132346_ok : checkTreeNode 12 85 12 [1,6,11,9,10,8,0,4,0,2,3] [] [] t132346 = true := by
  decide +kernel
def t132345 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132345_ok : checkTreeNode 12 85 12 [1,6,0,9,10,8,0,4,0,2,3] [11] [] t132345 = true := by
  decide +kernel
def t132344 : CertTree := (.conflictDup 1 3 8 11)
theorem t132344_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,0,4,11,2,3] [] [] t132344 = true := by
  decide +kernel
def t132343 : CertTree := (.conflictDup 2 4 5 7)
theorem t132343_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,11,4,0,2,3] [] [] t132343 = true := by
  decide +kernel
def t132342 : CertTree := (.conflictDup 2 4 4 6)
theorem t132342_ok : checkTreeNode 12 85 12 [1,6,10,9,11,8,0,4,0,2,3] [] [] t132342 = true := by
  decide +kernel
def t132341 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132341_ok : checkTreeNode 12 85 12 [1,6,10,9,0,8,0,4,0,2,3] [11] [] t132341 = true := by
  decide +kernel
def t132340 : CertTree := (.conflictDup 0 3 8 11)
theorem t132340_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,10,4,11,2,3] [] [] t132340 = true := by
  decide +kernel
def t132339 : CertTree := (.branch false t167966 [(3,t167967),(8,t167968)])
theorem t132339_ok : checkTreeNode 12 85 12 [1,6,9,0,11,8,10,4,0,2,3] [] [] t132339 = true := by
  dsimp only [t132339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167966_ok,t167967_ok,t167968_ok]
  decide +kernel
def t132338 : CertTree := (.branch false t167963 [(4,t167964),(8,t167965)])
theorem t132338_ok : checkTreeNode 12 85 12 [1,6,9,11,0,8,10,4,0,2,3] [] [] t132338 = true := by
  dsimp only [t132338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167963_ok,t167964_ok,t167965_ok]
  decide +kernel
def t132337 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t132337_ok : checkTreeNode 12 85 12 [1,6,9,0,0,8,10,4,0,2,3] [11] [] t132337 = true := by
  decide +kernel
def t132336 : CertTree := (.conflictDup 0 3 8 11)
theorem t132336_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,0,4,11,2,3] [] [] t132336 = true := by
  decide +kernel
def t132335 : CertTree := (.conflictDup 1 3 6 8)
theorem t132335_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,11,4,0,2,3] [] [] t132335 = true := by
  decide +kernel
def t132334 : CertTree := (.branch false t167960 [(6,t167961),(8,t167962)])
theorem t132334_ok : checkTreeNode 12 85 12 [1,6,9,11,10,8,0,4,0,2,3] [] [] t132334 = true := by
  dsimp only [t132334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167960_ok,t167961_ok,t167962_ok]
  decide +kernel
def t132333 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132333_ok : checkTreeNode 12 85 12 [1,6,9,0,10,8,0,4,0,2,3] [11] [] t132333 = true := by
  decide +kernel
def t132332 : CertTree := (.conflictDup 0 3 8 11)
theorem t132332_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,0,4,11,2,3] [] [] t132332 = true := by
  decide +kernel
def t132331 : CertTree := (.conflictDup 1 3 6 8)
theorem t132331_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,11,4,0,2,3] [] [] t132331 = true := by
  decide +kernel
def t132330 : CertTree := (.conflictDup 2 4 4 6)
theorem t132330_ok : checkTreeNode 12 85 12 [1,6,9,10,11,8,0,4,0,2,3] [] [] t132330 = true := by
  decide +kernel
def t132329 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t132329_ok : checkTreeNode 12 85 12 [1,6,9,10,0,8,0,4,0,2,3] [11] [] t132329 = true := by
  decide +kernel
def t132328 : CertTree := (.conflictDup 6 8 8 10)
theorem t132328_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,9,4,11,2,3] [] [] t132328 = true := by
  decide +kernel
def t132327 : CertTree := (.conflictDup 3 5 5 7)
theorem t132327_ok : checkTreeNode 12 85 12 [1,6,0,11,8,10,9,4,0,2,3] [] [] t132327 = true := by
  decide +kernel
def t132326 : CertTree := (.conflictDup 0 3 4 6)
theorem t132326_ok : checkTreeNode 12 85 12 [1,6,11,0,8,10,9,4,0,2,3] [] [] t132326 = true := by
  decide +kernel
def t132325 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132325_ok : checkTreeNode 12 85 12 [1,6,0,0,8,10,9,4,0,2,3] [11] [] t132325 = true := by
  decide +kernel
def t132324 : CertTree := (.conflictDup 6 8 8 10)
theorem t132324_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,9,4,11,2,3] [] [] t132324 = true := by
  decide +kernel
def t132323 : CertTree := (.branch false t167957 [(2,t167958),(8,t167959)])
theorem t132323_ok : checkTreeNode 12 85 12 [1,6,0,10,8,11,9,4,0,2,3] [] [] t132323 = true := by
  dsimp only [t132323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167957_ok,t167958_ok,t167959_ok]
  decide +kernel
def t132322 : CertTree := (.conflictDup 0 3 3 5)
theorem t132322_ok : checkTreeNode 12 85 12 [1,6,11,10,8,0,9,4,0,2,3] [] [] t132322 = true := by
  decide +kernel
def t132321 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132321_ok : checkTreeNode 12 85 12 [1,6,0,10,8,0,9,4,0,2,3] [11] [] t132321 = true := by
  decide +kernel
def t132320 : CertTree := (.conflictDup 1 3 8 11)
theorem t132320_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,9,4,11,2,3] [] [] t132320 = true := by
  decide +kernel
def t132319 : CertTree := (.branch false t167954 [(3,t167955),(8,t167956)])
theorem t132319_ok : checkTreeNode 12 85 12 [1,6,10,0,8,11,9,4,0,2,3] [] [] t132319 = true := by
  dsimp only [t132319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167954_ok,t167955_ok,t167956_ok]
  decide +kernel
def t132318 : CertTree := (.branch false t167951 [(5,t167952),(8,t167953)])
theorem t132318_ok : checkTreeNode 12 85 12 [1,6,10,11,8,0,9,4,0,2,3] [] [] t132318 = true := by
  dsimp only [t132318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167951_ok,t167952_ok,t167953_ok]
  decide +kernel
def t132317 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132317_ok : checkTreeNode 12 85 12 [1,6,10,0,8,0,9,4,0,2,3] [11] [] t132317 = true := by
  decide +kernel
def t132316 : CertTree := (.conflictDup 4 6 7 10)
theorem t132316_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,10,4,11,2,3] [] [] t132316 = true := by
  decide +kernel
def t132315 : CertTree := (.conflictDup 3 5 5 7)
theorem t132315_ok : checkTreeNode 12 85 12 [1,6,0,11,8,9,10,4,0,2,3] [] [] t132315 = true := by
  decide +kernel
def t132314 : CertTree := (.conflictDup 1 3 4 6)
theorem t132314_ok : checkTreeNode 12 85 12 [1,6,11,0,8,9,10,4,0,2,3] [] [] t132314 = true := by
  decide +kernel
def t132313 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t132313_ok : checkTreeNode 12 85 12 [1,6,0,0,8,9,10,4,0,2,3] [11] [] t132313 = true := by
  decide +kernel
def t132312 : CertTree := (.conflictDup 4 6 7 10)
theorem t132312_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,0,4,11,2,3] [] [] t132312 = true := by
  decide +kernel
def t132311 : CertTree := (.branch false t167948 [(2,t167949),(8,t167950)])
theorem t132311_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,11,4,0,2,3] [] [] t132311 = true := by
  dsimp only [t132311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167948_ok,t167949_ok,t167950_ok]
  decide +kernel
def t132310 : CertTree := (.conflictDup 1 3 4 6)
theorem t132310_ok : checkTreeNode 12 85 12 [1,6,11,10,8,9,0,4,0,2,3] [] [] t132310 = true := by
  decide +kernel
def t132309 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132309_ok : checkTreeNode 12 85 12 [1,6,0,10,8,9,0,4,0,2,3] [11] [] t132309 = true := by
  decide +kernel
def t132308 : CertTree := (.conflictDup 3 5 7 10)
theorem t132308_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,10,4,11,2,3] [] [] t132308 = true := by
  decide +kernel
def t132307 : CertTree := (.branch false t167945 [(2,t167946),(8,t167947)])
theorem t132307_ok : checkTreeNode 12 85 12 [1,6,0,9,8,11,10,4,0,2,3] [] [] t132307 = true := by
  dsimp only [t132307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167945_ok,t167946_ok,t167947_ok]
  decide +kernel
def t132306 : CertTree := (.conflictDup 1 3 3 5)
theorem t132306_ok : checkTreeNode 12 85 12 [1,6,11,9,8,0,10,4,0,2,3] [] [] t132306 = true := by
  decide +kernel
def t132305 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t132305_ok : checkTreeNode 12 85 12 [1,6,0,9,8,0,10,4,0,2,3] [11] [] t132305 = true := by
  decide +kernel
def t132304 : CertTree := (.conflictDup 3 5 7 10)
theorem t132304_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,0,4,11,2,3] [] [] t132304 = true := by
  decide +kernel
def t132303 : CertTree := (.branch false t167942 [(2,t167943),(8,t167944)])
theorem t132303_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,11,4,0,2,3] [] [] t132303 = true := by
  dsimp only [t132303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167942_ok,t167943_ok,t167944_ok]
  decide +kernel
def t132302 : CertTree := (.conflictDup 0 3 4 6)
theorem t132302_ok : checkTreeNode 12 85 12 [1,6,11,9,8,10,0,4,0,2,3] [] [] t132302 = true := by
  decide +kernel
def t132301 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t132301_ok : checkTreeNode 12 85 12 [1,6,0,9,8,10,0,4,0,2,3] [11] [] t132301 = true := by
  decide +kernel
def t132300 : CertTree := (.conflictDup 0 3 8 11)
theorem t132300_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,10,4,11,2,3] [] [] t132300 = true := by
  decide +kernel
def t132299 : CertTree := (.branch false t167939 [(3,t167940),(8,t167941)])
theorem t132299_ok : checkTreeNode 12 85 12 [1,6,9,0,8,11,10,4,0,2,3] [] [] t132299 = true := by
  dsimp only [t132299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167939_ok,t167940_ok,t167941_ok]
  decide +kernel
def t132298 : CertTree := (.branch false t167936 [(5,t167937),(8,t167938)])
theorem t132298_ok : checkTreeNode 12 85 12 [1,6,9,11,8,0,10,4,0,2,3] [] [] t132298 = true := by
  dsimp only [t132298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167936_ok,t167937_ok,t167938_ok]
  decide +kernel
def t132297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t132297_ok : checkTreeNode 12 85 12 [1,6,9,0,8,0,10,4,0,2,3] [11] [] t132297 = true := by
  decide +kernel
def t132296 : CertTree := (.conflictDup 0 3 8 11)
theorem t132296_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,0,4,11,2,3] [] [] t132296 = true := by
  decide +kernel
def t132295 : CertTree := (.conflictDup 1 3 6 8)
theorem t132295_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,11,4,0,2,3] [] [] t132295 = true := by
  decide +kernel
def t132294 : CertTree := (.branch false t167933 [(6,t167934),(8,t167935)])
theorem t132294_ok : checkTreeNode 12 85 12 [1,6,9,11,8,10,0,4,0,2,3] [] [] t132294 = true := by
  dsimp only [t132294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167933_ok,t167934_ok,t167935_ok]
  decide +kernel
def t132293 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t132293_ok : checkTreeNode 12 85 12 [1,6,9,0,8,10,0,4,0,2,3] [11] [] t132293 = true := by
  decide +kernel
def t132292 : CertTree := (.conflictDup 0 3 8 11)
theorem t132292_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,0,4,11,2,3] [] [] t132292 = true := by
  decide +kernel
def t132291 : CertTree := (.conflictDup 1 3 6 8)
theorem t132291_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,11,4,0,2,3] [] [] t132291 = true := by
  decide +kernel
def t132290 : CertTree := (.conflictDup 2 4 4 6)
theorem t132290_ok : checkTreeNode 12 85 12 [1,6,9,10,8,11,0,4,0,2,3] [] [] t132290 = true := by
  decide +kernel
def t132289 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t132289_ok : checkTreeNode 12 85 12 [1,6,9,10,8,0,0,4,0,2,3] [11] [] t132289 = true := by
  decide +kernel
def t93986 : CertTree := (.conflictDup 6 8 8 10)
theorem t93986_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,8,4,10,2,3] [] [] t93986 = true := by
  decide +kernel
def t93985 : CertTree := (.branch false t132409 [(2,t132410),(3,t132411),(8,t132412)])
theorem t93985_ok : checkTreeNode 12 85 11 [1,6,0,0,10,9,8,4,0,2,3] [] [] t93985 = true := by
  dsimp only [t93985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132409_ok,t132410_ok,t132411_ok,t132412_ok]
  decide +kernel
def t93984 : CertTree := (.branch false t132405 [(2,t132406),(4,t132407),(8,t132408)])
theorem t93984_ok : checkTreeNode 12 85 11 [1,6,0,10,0,9,8,4,0,2,3] [] [] t93984 = true := by
  dsimp only [t93984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132405_ok,t132406_ok,t132407_ok,t132408_ok]
  decide +kernel
def t93983 : CertTree := (.conflictDup 0 3 5 7)
theorem t93983_ok : checkTreeNode 12 85 11 [1,6,10,0,0,9,8,4,0,2,3] [] [] t93983 = true := by
  decide +kernel
def t93982 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93982_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,8,4,0,2,3] [10] [] t93982 = true := by
  decide +kernel
def t93981 : CertTree := (.conflictDup 6 8 8 10)
theorem t93981_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,8,4,10,2,3] [] [] t93981 = true := by
  decide +kernel
def t93980 : CertTree := (.branch false t132401 [(2,t132402),(3,t132403),(8,t132404)])
theorem t93980_ok : checkTreeNode 12 85 11 [1,6,0,0,9,10,8,4,0,2,3] [] [] t93980 = true := by
  dsimp only [t93980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132401_ok,t132402_ok,t132403_ok,t132404_ok]
  decide +kernel
def t93979 : CertTree := (.branch false t132397 [(2,t132398),(5,t132399),(8,t132400)])
theorem t93979_ok : checkTreeNode 12 85 11 [1,6,0,10,9,0,8,4,0,2,3] [] [] t93979 = true := by
  dsimp only [t93979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132397_ok,t132398_ok,t132399_ok,t132400_ok]
  decide +kernel
def t93978 : CertTree := (.branch false t132393 [(3,t132394),(5,t132395),(8,t132396)])
theorem t93978_ok : checkTreeNode 12 85 11 [1,6,10,0,9,0,8,4,0,2,3] [] [] t93978 = true := by
  dsimp only [t93978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132393_ok,t132394_ok,t132395_ok,t132396_ok]
  decide +kernel
def t93977 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93977_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,8,4,0,2,3] [10] [] t93977 = true := by
  decide +kernel
def t93976 : CertTree := (.conflictDup 6 8 8 10)
theorem t93976_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,8,4,10,2,3] [] [] t93976 = true := by
  decide +kernel
def t93975 : CertTree := (.branch false t132389 [(2,t132390),(4,t132391),(8,t132392)])
theorem t93975_ok : checkTreeNode 12 85 11 [1,6,0,9,0,10,8,4,0,2,3] [] [] t93975 = true := by
  dsimp only [t93975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132389_ok,t132390_ok,t132391_ok,t132392_ok]
  decide +kernel
def t93974 : CertTree := (.branch false t132385 [(2,t132386),(5,t132387),(8,t132388)])
theorem t93974_ok : checkTreeNode 12 85 11 [1,6,0,9,10,0,8,4,0,2,3] [] [] t93974 = true := by
  dsimp only [t93974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132385_ok,t132386_ok,t132387_ok,t132388_ok]
  decide +kernel
def t93973 : CertTree := (.branch false t132381 [(4,t132382),(5,t132383),(8,t132384)])
theorem t93973_ok : checkTreeNode 12 85 11 [1,6,10,9,0,0,8,4,0,2,3] [] [] t93973 = true := by
  dsimp only [t93973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132381_ok,t132382_ok,t132383_ok,t132384_ok]
  decide +kernel
def t93972 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t93972_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,8,4,0,2,3] [10] [] t93972 = true := by
  decide +kernel
def t93971 : CertTree := (.conflictDup 1 3 8 11)
theorem t93971_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,8,4,10,2,3] [] [] t93971 = true := by
  decide +kernel
def t93970 : CertTree := (.branch false t132377 [(3,t132378),(4,t132379),(8,t132380)])
theorem t93970_ok : checkTreeNode 12 85 11 [1,6,9,0,0,10,8,4,0,2,3] [] [] t93970 = true := by
  dsimp only [t93970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132377_ok,t132378_ok,t132379_ok,t132380_ok]
  decide +kernel
def t93969 : CertTree := (.branch false t132373 [(3,t132374),(5,t132375),(8,t132376)])
theorem t93969_ok : checkTreeNode 12 85 11 [1,6,9,0,10,0,8,4,0,2,3] [] [] t93969 = true := by
  dsimp only [t93969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132373_ok,t132374_ok,t132375_ok,t132376_ok]
  decide +kernel
def t93968 : CertTree := (.branch false t132369 [(4,t132370),(5,t132371),(8,t132372)])
theorem t93968_ok : checkTreeNode 12 85 11 [1,6,9,10,0,0,8,4,0,2,3] [] [] t93968 = true := by
  dsimp only [t93968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132369_ok,t132370_ok,t132371_ok,t132372_ok]
  decide +kernel
def t93967 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t93967_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,8,4,0,2,3] [10] [] t93967 = true := by
  decide +kernel
def t93966 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t93966_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,9,4,10,2,3] [] [] t93966 = true := by
  decide +kernel
def t93965 : CertTree := (.branch false t132365 [(2,t132366),(3,t132367),(8,t132368)])
theorem t93965_ok : checkTreeNode 12 85 11 [1,6,0,0,10,8,9,4,0,2,3] [] [] t93965 = true := by
  dsimp only [t93965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132365_ok,t132366_ok,t132367_ok,t132368_ok]
  decide +kernel
def t93964 : CertTree := (.branch false t132361 [(2,t132362),(4,t132363),(8,t132364)])
theorem t93964_ok : checkTreeNode 12 85 11 [1,6,0,10,0,8,9,4,0,2,3] [] [] t93964 = true := by
  dsimp only [t93964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132361_ok,t132362_ok,t132363_ok,t132364_ok]
  decide +kernel
def t93963 : CertTree := (.conflictDup 0 3 5 7)
theorem t93963_ok : checkTreeNode 12 85 11 [1,6,10,0,0,8,9,4,0,2,3] [] [] t93963 = true := by
  decide +kernel
def t93962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t93962_ok : checkTreeNode 12 85 11 [1,6,0,0,0,8,9,4,0,2,3] [10] [] t93962 = true := by
  decide +kernel
def t93961 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t93961_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,0,4,10,2,3] [] [] t93961 = true := by
  decide +kernel
def t93960 : CertTree := (.branch false t132357 [(2,t132358),(3,t132359),(8,t132360)])
theorem t93960_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,10,4,0,2,3] [] [] t93960 = true := by
  dsimp only [t93960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132357_ok,t132358_ok,t132359_ok,t132360_ok]
  decide +kernel
def t93959 : CertTree := (.branch false t132353 [(2,t132354),(6,t132355),(8,t132356)])
theorem t93959_ok : checkTreeNode 12 85 11 [1,6,0,10,9,8,0,4,0,2,3] [] [] t93959 = true := by
  dsimp only [t93959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132353_ok,t132354_ok,t132355_ok,t132356_ok]
  decide +kernel
def t93958 : CertTree := (.conflictDup 0 3 4 6)
theorem t93958_ok : checkTreeNode 12 85 11 [1,6,10,0,9,8,0,4,0,2,3] [] [] t93958 = true := by
  decide +kernel
def t93957 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93957_ok : checkTreeNode 12 85 11 [1,6,0,0,9,8,0,4,0,2,3] [10] [] t93957 = true := by
  decide +kernel
def t93956 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t93956_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,0,4,10,2,3] [] [] t93956 = true := by
  decide +kernel
def t93955 : CertTree := (.branch false t132349 [(2,t132350),(4,t132351),(8,t132352)])
theorem t93955_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,10,4,0,2,3] [] [] t93955 = true := by
  dsimp only [t93955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132349_ok,t132350_ok,t132351_ok,t132352_ok]
  decide +kernel
def t93954 : CertTree := (.branch false t132345 [(2,t132346),(6,t132347),(8,t132348)])
theorem t93954_ok : checkTreeNode 12 85 11 [1,6,0,9,10,8,0,4,0,2,3] [] [] t93954 = true := by
  dsimp only [t93954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132345_ok,t132346_ok,t132347_ok,t132348_ok]
  decide +kernel
def t93953 : CertTree := (.branch false t132341 [(4,t132342),(6,t132343),(8,t132344)])
theorem t93953_ok : checkTreeNode 12 85 11 [1,6,10,9,0,8,0,4,0,2,3] [] [] t93953 = true := by
  dsimp only [t93953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132341_ok,t132342_ok,t132343_ok,t132344_ok]
  decide +kernel
def t93952 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t93952_ok : checkTreeNode 12 85 11 [1,6,0,9,0,8,0,4,0,2,3] [10] [] t93952 = true := by
  decide +kernel
def t93951 : CertTree := (.conflictDup 1 3 8 11)
theorem t93951_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,0,4,10,2,3] [] [] t93951 = true := by
  decide +kernel
def t93950 : CertTree := (.branch false t132337 [(3,t132338),(4,t132339),(8,t132340)])
theorem t93950_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,10,4,0,2,3] [] [] t93950 = true := by
  dsimp only [t93950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132337_ok,t132338_ok,t132339_ok,t132340_ok]
  decide +kernel
def t93949 : CertTree := (.branch false t132333 [(3,t132334),(6,t132335),(8,t132336)])
theorem t93949_ok : checkTreeNode 12 85 11 [1,6,9,0,10,8,0,4,0,2,3] [] [] t93949 = true := by
  dsimp only [t93949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132333_ok,t132334_ok,t132335_ok,t132336_ok]
  decide +kernel
def t93948 : CertTree := (.branch false t132329 [(4,t132330),(6,t132331),(8,t132332)])
theorem t93948_ok : checkTreeNode 12 85 11 [1,6,9,10,0,8,0,4,0,2,3] [] [] t93948 = true := by
  dsimp only [t93948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132329_ok,t132330_ok,t132331_ok,t132332_ok]
  decide +kernel
def t93947 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t93947_ok : checkTreeNode 12 85 11 [1,6,9,0,0,8,0,4,0,2,3] [10] [] t93947 = true := by
  decide +kernel
def t93946 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93946_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,9,4,10,2,3] [] [] t93946 = true := by
  decide +kernel
def t93945 : CertTree := (.branch false t132325 [(2,t132326),(3,t132327),(8,t132328)])
theorem t93945_ok : checkTreeNode 12 85 11 [1,6,0,0,8,10,9,4,0,2,3] [] [] t93945 = true := by
  dsimp only [t93945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132325_ok,t132326_ok,t132327_ok,t132328_ok]
  decide +kernel
def t93944 : CertTree := (.branch false t132321 [(2,t132322),(5,t132323),(8,t132324)])
theorem t93944_ok : checkTreeNode 12 85 11 [1,6,0,10,8,0,9,4,0,2,3] [] [] t93944 = true := by
  dsimp only [t93944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132321_ok,t132322_ok,t132323_ok,t132324_ok]
  decide +kernel
def t93943 : CertTree := (.branch false t132317 [(3,t132318),(5,t132319),(8,t132320)])
theorem t93943_ok : checkTreeNode 12 85 11 [1,6,10,0,8,0,9,4,0,2,3] [] [] t93943 = true := by
  dsimp only [t93943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132317_ok,t132318_ok,t132319_ok,t132320_ok]
  decide +kernel
def t93942 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93942_ok : checkTreeNode 12 85 11 [1,6,0,0,8,0,9,4,0,2,3] [10] [] t93942 = true := by
  decide +kernel
def t93941 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t93941_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,0,4,10,2,3] [] [] t93941 = true := by
  decide +kernel
def t93940 : CertTree := (.branch false t132313 [(2,t132314),(3,t132315),(8,t132316)])
theorem t93940_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,10,4,0,2,3] [] [] t93940 = true := by
  dsimp only [t93940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132313_ok,t132314_ok,t132315_ok,t132316_ok]
  decide +kernel
def t93939 : CertTree := (.branch false t132309 [(2,t132310),(6,t132311),(8,t132312)])
theorem t93939_ok : checkTreeNode 12 85 11 [1,6,0,10,8,9,0,4,0,2,3] [] [] t93939 = true := by
  dsimp only [t93939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132309_ok,t132310_ok,t132311_ok,t132312_ok]
  decide +kernel
def t93938 : CertTree := (.conflictDup 0 3 4 6)
theorem t93938_ok : checkTreeNode 12 85 11 [1,6,10,0,8,9,0,4,0,2,3] [] [] t93938 = true := by
  decide +kernel
def t93937 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93937_ok : checkTreeNode 12 85 11 [1,6,0,0,8,9,0,4,0,2,3] [10] [] t93937 = true := by
  decide +kernel
def t93936 : CertTree := (.dual 10001 [(1667,p 0x89a318a24318818c2),(3333,p 0x1134631418c6)] [])
theorem t93936_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,0,4,10,2,3] [] [] t93936 = true := by
  decide +kernel
def t93935 : CertTree := (.branch false t132305 [(2,t132306),(5,t132307),(8,t132308)])
theorem t93935_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,10,4,0,2,3] [] [] t93935 = true := by
  dsimp only [t93935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132305_ok,t132306_ok,t132307_ok,t132308_ok]
  decide +kernel
def t93934 : CertTree := (.branch false t132301 [(2,t132302),(6,t132303),(8,t132304)])
theorem t93934_ok : checkTreeNode 12 85 11 [1,6,0,9,8,10,0,4,0,2,3] [] [] t93934 = true := by
  dsimp only [t93934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132301_ok,t132302_ok,t132303_ok,t132304_ok]
  decide +kernel
def t93933 : CertTree := (.conflictDup 0 3 3 5)
theorem t93933_ok : checkTreeNode 12 85 11 [1,6,10,9,8,0,0,4,0,2,3] [] [] t93933 = true := by
  decide +kernel
def t93932 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93932_ok : checkTreeNode 12 85 11 [1,6,0,9,8,0,0,4,0,2,3] [10] [] t93932 = true := by
  decide +kernel
def t93931 : CertTree := (.conflictDup 1 3 8 11)
theorem t93931_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,0,4,10,2,3] [] [] t93931 = true := by
  decide +kernel
def t93930 : CertTree := (.branch false t132297 [(3,t132298),(5,t132299),(8,t132300)])
theorem t93930_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,10,4,0,2,3] [] [] t93930 = true := by
  dsimp only [t93930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132297_ok,t132298_ok,t132299_ok,t132300_ok]
  decide +kernel
def t93929 : CertTree := (.branch false t132293 [(3,t132294),(6,t132295),(8,t132296)])
theorem t93929_ok : checkTreeNode 12 85 11 [1,6,9,0,8,10,0,4,0,2,3] [] [] t93929 = true := by
  dsimp only [t93929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132293_ok,t132294_ok,t132295_ok,t132296_ok]
  decide +kernel
def t93928 : CertTree := (.branch false t132289 [(5,t132290),(6,t132291),(8,t132292)])
theorem t93928_ok : checkTreeNode 12 85 11 [1,6,9,10,8,0,0,4,0,2,3] [] [] t93928 = true := by
  dsimp only [t93928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t132289_ok,t132290_ok,t132291_ok,t132292_ok]
  decide +kernel
def t93927 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t93927_ok : checkTreeNode 12 85 11 [1,6,9,0,8,0,0,4,0,2,3] [10] [] t93927 = true := by
  decide +kernel
def t57173 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t57173_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,8,4,9,2,3] [] [] t57173 = true := by
  decide +kernel
def t57172 : CertTree := (.branch false t93982 [(2,t93983),(3,t93984),(4,t93985),(8,t93986)])
theorem t57172_ok : checkTreeNode 12 85 10 [1,6,0,0,0,9,8,4,0,2,3] [] [] t57172 = true := by
  dsimp only [t57172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93982_ok,t93983_ok,t93984_ok,t93985_ok,t93986_ok]
  decide +kernel
def t57171 : CertTree := (.branch false t93977 [(2,t93978),(3,t93979),(5,t93980),(8,t93981)])
theorem t57171_ok : checkTreeNode 12 85 10 [1,6,0,0,9,0,8,4,0,2,3] [] [] t57171 = true := by
  dsimp only [t57171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93977_ok,t93978_ok,t93979_ok,t93980_ok,t93981_ok]
  decide +kernel
def t57170 : CertTree := (.branch false t93972 [(2,t93973),(4,t93974),(5,t93975),(8,t93976)])
theorem t57170_ok : checkTreeNode 12 85 10 [1,6,0,9,0,0,8,4,0,2,3] [] [] t57170 = true := by
  dsimp only [t57170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93972_ok,t93973_ok,t93974_ok,t93975_ok,t93976_ok]
  decide +kernel
def t57169 : CertTree := (.branch false t93967 [(3,t93968),(4,t93969),(5,t93970),(8,t93971)])
theorem t57169_ok : checkTreeNode 12 85 10 [1,6,9,0,0,0,8,4,0,2,3] [] [] t57169 = true := by
  dsimp only [t57169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93967_ok,t93968_ok,t93969_ok,t93970_ok,t93971_ok]
  decide +kernel
def t57168 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t57168_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,8,4,0,2,3] [9] [] t57168 = true := by
  decide +kernel
def t57167 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t57167_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,0,4,9,2,3] [] [] t57167 = true := by
  decide +kernel
def t57166 : CertTree := (.branch false t93962 [(2,t93963),(3,t93964),(4,t93965),(8,t93966)])
theorem t57166_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,9,4,0,2,3] [] [] t57166 = true := by
  dsimp only [t57166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93962_ok,t93963_ok,t93964_ok,t93965_ok,t93966_ok]
  decide +kernel
def t57165 : CertTree := (.branch false t93957 [(2,t93958),(3,t93959),(6,t93960),(8,t93961)])
theorem t57165_ok : checkTreeNode 12 85 10 [1,6,0,0,9,8,0,4,0,2,3] [] [] t57165 = true := by
  dsimp only [t57165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93957_ok,t93958_ok,t93959_ok,t93960_ok,t93961_ok]
  decide +kernel
def t57164 : CertTree := (.branch false t93952 [(2,t93953),(4,t93954),(6,t93955),(8,t93956)])
theorem t57164_ok : checkTreeNode 12 85 10 [1,6,0,9,0,8,0,4,0,2,3] [] [] t57164 = true := by
  dsimp only [t57164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93952_ok,t93953_ok,t93954_ok,t93955_ok,t93956_ok]
  decide +kernel
def t57163 : CertTree := (.branch false t93947 [(3,t93948),(4,t93949),(6,t93950),(8,t93951)])
theorem t57163_ok : checkTreeNode 12 85 10 [1,6,9,0,0,8,0,4,0,2,3] [] [] t57163 = true := by
  dsimp only [t57163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93947_ok,t93948_ok,t93949_ok,t93950_ok,t93951_ok]
  decide +kernel
def t57162 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57162_ok : checkTreeNode 12 85 10 [1,6,0,0,0,8,0,4,0,2,3] [9] [] t57162 = true := by
  decide +kernel
def t57161 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t57161_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,0,4,9,2,3] [] [] t57161 = true := by
  decide +kernel
def t57160 : CertTree := (.branch false t93942 [(2,t93943),(3,t93944),(5,t93945),(8,t93946)])
theorem t57160_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,9,4,0,2,3] [] [] t57160 = true := by
  dsimp only [t57160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93942_ok,t93943_ok,t93944_ok,t93945_ok,t93946_ok]
  decide +kernel
def t57159 : CertTree := (.branch false t93937 [(2,t93938),(3,t93939),(6,t93940),(8,t93941)])
theorem t57159_ok : checkTreeNode 12 85 10 [1,6,0,0,8,9,0,4,0,2,3] [] [] t57159 = true := by
  dsimp only [t57159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93937_ok,t93938_ok,t93939_ok,t93940_ok,t93941_ok]
  decide +kernel
def t57158 : CertTree := (.branch false t93932 [(2,t93933),(5,t93934),(6,t93935),(8,t93936)])
theorem t57158_ok : checkTreeNode 12 85 10 [1,6,0,9,8,0,0,4,0,2,3] [] [] t57158 = true := by
  dsimp only [t57158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93932_ok,t93933_ok,t93934_ok,t93935_ok,t93936_ok]
  decide +kernel
def t57157 : CertTree := (.branch false t93927 [(3,t93928),(5,t93929),(6,t93930),(8,t93931)])
theorem t57157_ok : checkTreeNode 12 85 10 [1,6,9,0,8,0,0,4,0,2,3] [] [] t57157 = true := by
  dsimp only [t57157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93927_ok,t93928_ok,t93929_ok,t93930_ok,t93931_ok]
  decide +kernel
def t57156 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t57156_ok : checkTreeNode 12 85 10 [1,6,0,0,8,0,0,4,0,2,3] [9] [] t57156 = true := by
  decide +kernel
def t31672 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t31672_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,0,0,0,5,2] [] [] t31672 = true := by
  decide +kernel
def t31671 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t31671_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,0,0,5,2] [8] [] t31671 = true := by
  decide +kernel
def t30518 : CertTree := (.dual 10001 [(234,p 0x5d73cf34418820c2),(351,p 0x54f3cd2c418820c2),(351,p 0x4cf3cd2c318818c2),(204,p 0x4cf3cd24318818c2),(410,p 0x3cf34b24318818c2),(146,p 0x79e69620c6),(29,p 0x79e69618c6),(1140,p 0x79a59218c6)] [])
theorem t30518_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,0,4,8,2,3] [] [] t30518 = true := by
  decide +kernel
def t30517 : CertTree := (.branch false t57168 [(2,t57169),(3,t57170),(4,t57171),(5,t57172),(8,t57173)])
theorem t30517_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,8,4,0,2,3] [] [] t30517 = true := by
  dsimp only [t30517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57168_ok,t57169_ok,t57170_ok,t57171_ok,t57172_ok,t57173_ok]
  decide +kernel
def t30516 : CertTree := (.branch false t57162 [(2,t57163),(3,t57164),(4,t57165),(6,t57166),(8,t57167)])
theorem t30516_ok : checkTreeNode 12 85 9 [1,6,0,0,0,8,0,4,0,2,3] [] [] t30516 = true := by
  dsimp only [t30516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57162_ok,t57163_ok,t57164_ok,t57165_ok,t57166_ok,t57167_ok]
  decide +kernel
def t30515 : CertTree := (.branch false t57156 [(2,t57157),(3,t57158),(5,t57159),(6,t57160),(8,t57161)])
theorem t30515_ok : checkTreeNode 12 85 9 [1,6,0,0,8,0,0,4,0,2,3] [] [] t30515 = true := by
  dsimp only [t30515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57156_ok,t57157_ok,t57158_ok,t57159_ok,t57160_ok,t57161_ok]
  decide +kernel
end Pure12L85
