import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209889 : CertTree := (.conflictDup 1 4 7 11)
theorem t209889_ok : checkTreeNode 12 85 16 [1,6,10,12,9,14,4,15,8,3,2] [] [] t209889 = true := by
  decide +kernel
def t209888 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209888_ok : checkTreeNode 12 85 16 [1,6,10,12,9,14,4,0,8,3,2] [15] [] t209888 = true := by
  decide +kernel
def t209887 : CertTree := (.conflictDup 4 7 7 10)
theorem t209887_ok : checkTreeNode 12 85 16 [1,6,14,9,10,12,4,15,8,3,2] [] [] t209887 = true := by
  decide +kernel
def t209886 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209886_ok : checkTreeNode 12 85 16 [1,6,14,9,10,12,4,0,8,3,2] [15] [] t209886 = true := by
  decide +kernel
def t206861 : CertTree := (.conflictDup 4 6 7 10)
theorem t206861_ok : checkTreeNode 12 85 15 [1,6,0,10,9,14,4,12,8,3,2] [] [] t206861 = true := by
  decide +kernel
def t206860 : CertTree := (.conflictDup 1 3 7 9)
theorem t206860_ok : checkTreeNode 12 85 15 [1,6,14,10,9,0,4,12,8,3,2] [] [] t206860 = true := by
  decide +kernel
def t206859 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206859_ok : checkTreeNode 12 85 15 [1,6,0,10,9,0,4,12,8,3,2] [14] [] t206859 = true := by
  decide +kernel
def t206858 : CertTree := (.conflictDup 4 7 7 10)
theorem t206858_ok : checkTreeNode 12 85 15 [1,6,0,10,9,12,4,14,8,3,2] [] [] t206858 = true := by
  decide +kernel
def t206857 : CertTree := (.conflictDup 0 3 4 6)
theorem t206857_ok : checkTreeNode 12 85 15 [1,6,14,10,9,12,4,0,8,3,2] [] [] t206857 = true := by
  decide +kernel
def t206856 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206856_ok : checkTreeNode 12 85 15 [1,6,0,10,9,12,4,0,8,3,2] [14] [] t206856 = true := by
  decide +kernel
def t206855 : CertTree := (.conflictDup 2 4 7 9)
theorem t206855_ok : checkTreeNode 12 85 15 [1,6,10,12,9,0,4,14,8,3,2] [] [] t206855 = true := by
  decide +kernel
def t206854 : CertTree := (.branch false t209888 [(7,t209889)])
theorem t206854_ok : checkTreeNode 12 85 15 [1,6,10,12,9,14,4,0,8,3,2] [] [] t206854 = true := by
  dsimp only [t206854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209888_ok,t209889_ok]
  decide +kernel
def t206853 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t206853_ok : checkTreeNode 12 85 15 [1,6,10,12,9,0,4,0,8,3,2] [14] [] t206853 = true := by
  decide +kernel
def t206852 : CertTree := (.conflictDup 4 6 6 9)
theorem t206852_ok : checkTreeNode 12 85 15 [1,6,0,9,10,14,4,12,8,3,2] [] [] t206852 = true := by
  decide +kernel
def t206851 : CertTree := (.conflictDup 2 4 7 10)
theorem t206851_ok : checkTreeNode 12 85 15 [1,6,14,9,10,0,4,12,8,3,2] [] [] t206851 = true := by
  decide +kernel
def t206850 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206850_ok : checkTreeNode 12 85 15 [1,6,0,9,10,0,4,12,8,3,2] [14] [] t206850 = true := by
  decide +kernel
def t206849 : CertTree := (.conflictDup 4 6 7 9)
theorem t206849_ok : checkTreeNode 12 85 15 [1,6,0,9,10,12,4,14,8,3,2] [] [] t206849 = true := by
  decide +kernel
def t206848 : CertTree := (.branch false t209886 [(7,t209887)])
theorem t206848_ok : checkTreeNode 12 85 15 [1,6,14,9,10,12,4,0,8,3,2] [] [] t206848 = true := by
  dsimp only [t206848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209886_ok,t209887_ok]
  decide +kernel
def t206847 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206847_ok : checkTreeNode 12 85 15 [1,6,0,9,10,12,4,0,8,3,2] [14] [] t206847 = true := by
  decide +kernel
def t206846 : CertTree := (.conflictDup 4 6 8 11)
theorem t206846_ok : checkTreeNode 12 85 15 [1,6,11,0,10,9,4,8,14,3,2] [] [] t206846 = true := by
  decide +kernel
def t206845 : CertTree := (.conflictDup 1 4 4 8)
theorem t206845_ok : checkTreeNode 12 85 15 [1,6,11,14,10,9,4,8,0,3,2] [] [] t206845 = true := by
  decide +kernel
def t206844 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206844_ok : checkTreeNode 12 85 15 [1,6,11,0,10,9,4,8,0,3,2] [14] [] t206844 = true := by
  decide +kernel
def t206843 : CertTree := (.conflictDup 0 3 8 10)
theorem t206843_ok : checkTreeNode 12 85 15 [1,6,10,0,11,9,4,8,14,3,2] [] [] t206843 = true := by
  decide +kernel
def t206842 : CertTree := (.conflictDup 2 4 4 7)
theorem t206842_ok : checkTreeNode 12 85 15 [1,6,10,14,11,9,4,8,0,3,2] [] [] t206842 = true := by
  decide +kernel
def t206841 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206841_ok : checkTreeNode 12 85 15 [1,6,10,0,11,9,4,8,0,3,2] [14] [] t206841 = true := by
  decide +kernel
def t206840 : CertTree := (.conflictDup 2 4 8 11)
theorem t206840_ok : checkTreeNode 12 85 15 [1,6,10,9,13,11,4,8,14,3,2] [] [] t206840 = true := by
  decide +kernel
def t206839 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t206839_ok : checkTreeNode 12 85 15 [1,6,10,9,13,11,4,8,0,3,2] [14] [] t206839 = true := by
  decide +kernel
def t198342 : CertTree := (.conflictDup 6 8 8 10)
theorem t198342_ok : checkTreeNode 12 85 14 [1,6,8,9,11,10,12,4,13,3,2] [] [] t198342 = true := by
  decide +kernel
def t198341 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t198341_ok : checkTreeNode 12 85 14 [1,6,8,9,11,10,12,4,0,3,2] [13] [] t198341 = true := by
  decide +kernel
def t198019 : CertTree := (.branch false t206859 [(2,t206860),(5,t206861)])
theorem t198019_ok : checkTreeNode 12 85 14 [1,6,0,10,9,0,4,12,8,3,2] [] [] t198019 = true := by
  dsimp only [t198019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206859_ok,t206860_ok,t206861_ok]
  decide +kernel
def t198018 : CertTree := (.branch false t206856 [(2,t206857),(7,t206858)])
theorem t198018_ok : checkTreeNode 12 85 14 [1,6,0,10,9,12,4,0,8,3,2] [] [] t198018 = true := by
  dsimp only [t198018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206856_ok,t206857_ok,t206858_ok]
  decide +kernel
def t198017 : CertTree := (.branch false t206853 [(5,t206854),(7,t206855)])
theorem t198017_ok : checkTreeNode 12 85 14 [1,6,10,12,9,0,4,0,8,3,2] [] [] t198017 = true := by
  dsimp only [t198017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206853_ok,t206854_ok,t206855_ok]
  decide +kernel
def t198016 : CertTree := (.branch false t206850 [(2,t206851),(5,t206852)])
theorem t198016_ok : checkTreeNode 12 85 14 [1,6,0,9,10,0,4,12,8,3,2] [] [] t198016 = true := by
  dsimp only [t198016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206850_ok,t206851_ok,t206852_ok]
  decide +kernel
def t198015 : CertTree := (.branch false t206847 [(2,t206848),(7,t206849)])
theorem t198015_ok : checkTreeNode 12 85 14 [1,6,0,9,10,12,4,0,8,3,2] [] [] t198015 = true := by
  dsimp only [t198015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206847_ok,t206848_ok,t206849_ok]
  decide +kernel
def t198014 : CertTree := (.branch false t206844 [(3,t206845),(8,t206846)])
theorem t198014_ok : checkTreeNode 12 85 14 [1,6,11,0,10,9,4,8,0,3,2] [] [] t198014 = true := by
  dsimp only [t198014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206844_ok,t206845_ok,t206846_ok]
  decide +kernel
def t198013 : CertTree := (.branch false t206841 [(3,t206842),(8,t206843)])
theorem t198013_ok : checkTreeNode 12 85 14 [1,6,10,0,11,9,4,8,0,3,2] [] [] t198013 = true := by
  dsimp only [t198013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206841_ok,t206842_ok,t206843_ok]
  decide +kernel
def t198012 : CertTree := (.conflictDup 3 6 6 11)
theorem t198012_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,4,8,13,3,2] [] [] t198012 = true := by
  decide +kernel
def t198011 : CertTree := (.conflictDup 0 4 4 8)
theorem t198011_ok : checkTreeNode 12 85 14 [1,6,13,11,9,10,4,8,0,3,2] [] [] t198011 = true := by
  decide +kernel
def t198010 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198010_ok : checkTreeNode 12 85 14 [1,6,0,11,9,10,4,8,0,3,2] [13] [] t198010 = true := by
  decide +kernel
def t198009 : CertTree := (.conflictDup 0 3 8 11)
theorem t198009_ok : checkTreeNode 12 85 14 [1,6,11,0,9,10,4,8,13,3,2] [] [] t198009 = true := by
  decide +kernel
def t198008 : CertTree := (.conflictDup 3 5 5 8)
theorem t198008_ok : checkTreeNode 12 85 14 [1,6,11,13,9,10,4,8,0,3,2] [] [] t198008 = true := by
  decide +kernel
def t198007 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t198007_ok : checkTreeNode 12 85 14 [1,6,11,0,9,10,4,8,0,3,2] [13] [] t198007 = true := by
  decide +kernel
def t198006 : CertTree := (.conflictDup 4 7 7 10)
theorem t198006_ok : checkTreeNode 12 85 14 [1,6,0,10,9,11,4,8,13,3,2] [] [] t198006 = true := by
  decide +kernel
def t198005 : CertTree := (.conflictDup 2 4 5 8)
theorem t198005_ok : checkTreeNode 12 85 14 [1,6,13,10,9,11,4,8,0,3,2] [] [] t198005 = true := by
  decide +kernel
def t198004 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t198004_ok : checkTreeNode 12 85 14 [1,6,0,10,9,11,4,8,0,3,2] [13] [] t198004 = true := by
  decide +kernel
def t198003 : CertTree := (.conflictDup 0 3 8 11)
theorem t198003_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,4,8,13,3,2] [] [] t198003 = true := by
  decide +kernel
def t198002 : CertTree := (.conflictDup 1 3 5 7)
theorem t198002_ok : checkTreeNode 12 85 14 [1,6,11,10,9,13,4,8,0,3,2] [] [] t198002 = true := by
  decide +kernel
def t198001 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t198001_ok : checkTreeNode 12 85 14 [1,6,11,10,9,0,4,8,0,3,2] [13] [] t198001 = true := by
  decide +kernel
def t198000 : CertTree := (.conflictDup 1 3 8 10)
theorem t198000_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,4,8,13,3,2] [] [] t198000 = true := by
  decide +kernel
def t197999 : CertTree := (.conflictDup 2 4 5 8)
theorem t197999_ok : checkTreeNode 12 85 14 [1,6,10,13,9,11,4,8,0,3,2] [] [] t197999 = true := by
  decide +kernel
def t197998 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197998_ok : checkTreeNode 12 85 14 [1,6,10,0,9,11,4,8,0,3,2] [13] [] t197998 = true := by
  decide +kernel
def t197997 : CertTree := (.conflictDup 1 3 8 10)
theorem t197997_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,4,8,13,3,2] [] [] t197997 = true := by
  decide +kernel
def t197996 : CertTree := (.conflictDup 0 3 5 7)
theorem t197996_ok : checkTreeNode 12 85 14 [1,6,10,11,9,13,4,8,0,3,2] [] [] t197996 = true := by
  decide +kernel
def t197995 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197995_ok : checkTreeNode 12 85 14 [1,6,10,11,9,0,4,8,0,3,2] [13] [] t197995 = true := by
  decide +kernel
def t197994 : CertTree := (.conflictDup 4 6 7 9)
theorem t197994_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,4,8,13,3,2] [] [] t197994 = true := by
  decide +kernel
def t197993 : CertTree := (.conflictDup 2 4 5 8)
theorem t197993_ok : checkTreeNode 12 85 14 [1,6,13,9,11,10,4,8,0,3,2] [] [] t197993 = true := by
  decide +kernel
def t197992 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197992_ok : checkTreeNode 12 85 14 [1,6,0,9,11,10,4,8,0,3,2] [13] [] t197992 = true := by
  decide +kernel
def t197991 : CertTree := (.conflictDup 0 3 8 11)
theorem t197991_ok : checkTreeNode 12 85 14 [1,6,11,9,0,10,4,8,13,3,2] [] [] t197991 = true := by
  decide +kernel
def t197990 : CertTree := (.conflictDup 3 5 5 8)
theorem t197990_ok : checkTreeNode 12 85 14 [1,6,11,9,13,10,4,8,0,3,2] [] [] t197990 = true := by
  decide +kernel
def t197989 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197989_ok : checkTreeNode 12 85 14 [1,6,11,9,0,10,4,8,0,3,2] [13] [] t197989 = true := by
  decide +kernel
def t197988 : CertTree := (.conflictDup 4 6 7 9)
theorem t197988_ok : checkTreeNode 12 85 14 [1,6,0,9,10,11,4,8,13,3,2] [] [] t197988 = true := by
  decide +kernel
def t197987 : CertTree := (.conflictDup 1 3 3 5)
theorem t197987_ok : checkTreeNode 12 85 14 [1,6,13,9,10,11,4,8,0,3,2] [] [] t197987 = true := by
  decide +kernel
def t197986 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t197986_ok : checkTreeNode 12 85 14 [1,6,0,9,10,11,4,8,0,3,2] [13] [] t197986 = true := by
  decide +kernel
def t197985 : CertTree := (.conflictDup 0 3 8 11)
theorem t197985_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,4,8,13,3,2] [] [] t197985 = true := by
  decide +kernel
def t197984 : CertTree := (.conflictDup 1 3 5 7)
theorem t197984_ok : checkTreeNode 12 85 14 [1,6,11,9,10,13,4,8,0,3,2] [] [] t197984 = true := by
  decide +kernel
def t197983 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197983_ok : checkTreeNode 12 85 14 [1,6,11,9,10,0,4,8,0,3,2] [13] [] t197983 = true := by
  decide +kernel
def t197982 : CertTree := (.conflictDup 1 3 8 10)
theorem t197982_ok : checkTreeNode 12 85 14 [1,6,10,9,0,11,4,8,13,3,2] [] [] t197982 = true := by
  decide +kernel
def t197981 : CertTree := (.branch false t206839 [(8,t206840)])
theorem t197981_ok : checkTreeNode 12 85 14 [1,6,10,9,13,11,4,8,0,3,2] [] [] t197981 = true := by
  dsimp only [t197981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206839_ok,t206840_ok]
  decide +kernel
def t197980 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197980_ok : checkTreeNode 12 85 14 [1,6,10,9,0,11,4,8,0,3,2] [13] [] t197980 = true := by
  decide +kernel
def t197979 : CertTree := (.conflictDup 1 3 8 10)
theorem t197979_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,4,8,13,3,2] [] [] t197979 = true := by
  decide +kernel
def t197978 : CertTree := (.conflictDup 1 4 5 8)
theorem t197978_ok : checkTreeNode 12 85 14 [1,6,10,9,11,13,4,8,0,3,2] [] [] t197978 = true := by
  decide +kernel
def t197977 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197977_ok : checkTreeNode 12 85 14 [1,6,10,9,11,0,4,8,0,3,2] [13] [] t197977 = true := by
  decide +kernel
def t197976 : CertTree := (.conflictDup 0 3 8 10)
theorem t197976_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,4,8,13,3,2] [] [] t197976 = true := by
  decide +kernel
def t197975 : CertTree := (.conflictDup 2 4 5 8)
theorem t197975_ok : checkTreeNode 12 85 14 [1,6,9,13,11,10,4,8,0,3,2] [] [] t197975 = true := by
  decide +kernel
def t197974 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197974_ok : checkTreeNode 12 85 14 [1,6,9,0,11,10,4,8,0,3,2] [13] [] t197974 = true := by
  decide +kernel
def t197973 : CertTree := (.conflictDup 0 3 8 10)
theorem t197973_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,4,8,13,3,2] [] [] t197973 = true := by
  decide +kernel
def t197972 : CertTree := (.conflictDup 0 4 4 7)
theorem t197972_ok : checkTreeNode 12 85 14 [1,6,9,11,13,10,4,8,0,3,2] [] [] t197972 = true := by
  decide +kernel
def t197971 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197971_ok : checkTreeNode 12 85 14 [1,6,9,11,0,10,4,8,0,3,2] [13] [] t197971 = true := by
  decide +kernel
def t197970 : CertTree := (.conflictDup 0 3 8 10)
theorem t197970_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,4,8,13,3,2] [] [] t197970 = true := by
  decide +kernel
def t197969 : CertTree := (.conflictDup 0 4 4 7)
theorem t197969_ok : checkTreeNode 12 85 14 [1,6,9,11,10,13,4,8,0,3,2] [] [] t197969 = true := by
  decide +kernel
def t197968 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197968_ok : checkTreeNode 12 85 14 [1,6,9,11,10,0,4,8,0,3,2] [13] [] t197968 = true := by
  decide +kernel
def t197967 : CertTree := (.conflictDup 0 3 8 10)
theorem t197967_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,4,8,13,3,2] [] [] t197967 = true := by
  decide +kernel
def t197966 : CertTree := (.conflictDup 1 4 5 8)
theorem t197966_ok : checkTreeNode 12 85 14 [1,6,9,10,11,13,4,8,0,3,2] [] [] t197966 = true := by
  decide +kernel
def t197965 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t197965_ok : checkTreeNode 12 85 14 [1,6,9,10,11,0,4,8,0,3,2] [13] [] t197965 = true := by
  decide +kernel
def t179096 : CertTree := (.conflictDup 0 3 8 10)
theorem t179096_ok : checkTreeNode 12 85 13 [1,6,8,0,11,10,9,4,12,3,2] [] [] t179096 = true := by
  decide +kernel
def t179095 : CertTree := (.conflictDup 3 5 5 8)
theorem t179095_ok : checkTreeNode 12 85 13 [1,6,8,12,11,10,9,4,0,3,2] [] [] t179095 = true := by
  decide +kernel
def t179094 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179094_ok : checkTreeNode 12 85 13 [1,6,8,0,11,10,9,4,0,3,2] [12] [] t179094 = true := by
  decide +kernel
def t179093 : CertTree := (.conflictDup 0 3 8 10)
theorem t179093_ok : checkTreeNode 12 85 13 [1,6,8,0,10,11,9,4,12,3,2] [] [] t179093 = true := by
  decide +kernel
def t179092 : CertTree := (.conflictDup 2 4 5 7)
theorem t179092_ok : checkTreeNode 12 85 13 [1,6,8,12,10,11,9,4,0,3,2] [] [] t179092 = true := by
  decide +kernel
def t179091 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t179091_ok : checkTreeNode 12 85 13 [1,6,8,0,10,11,9,4,0,3,2] [12] [] t179091 = true := by
  decide +kernel
def t179090 : CertTree := (.conflictDup 0 3 8 10)
theorem t179090_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,9,4,12,3,2] [] [] t179090 = true := by
  decide +kernel
def t179089 : CertTree := (.conflictDup 1 4 5 8)
theorem t179089_ok : checkTreeNode 12 85 13 [1,6,8,11,10,12,9,4,0,3,2] [] [] t179089 = true := by
  decide +kernel
def t179088 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179088_ok : checkTreeNode 12 85 13 [1,6,8,11,10,0,9,4,0,3,2] [12] [] t179088 = true := by
  decide +kernel
def t179087 : CertTree := (.conflictDup 0 3 8 10)
theorem t179087_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,9,4,12,3,2] [] [] t179087 = true := by
  decide +kernel
def t179086 : CertTree := (.conflictDup 0 4 5 8)
theorem t179086_ok : checkTreeNode 12 85 13 [1,6,8,10,11,12,9,4,0,3,2] [] [] t179086 = true := by
  decide +kernel
def t179085 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t179085_ok : checkTreeNode 12 85 13 [1,6,8,10,11,0,9,4,0,3,2] [12] [] t179085 = true := by
  decide +kernel
def t179084 : CertTree := (.conflictDup 0 3 8 10)
theorem t179084_ok : checkTreeNode 12 85 13 [1,6,8,10,11,9,0,4,12,3,2] [] [] t179084 = true := by
  decide +kernel
def t179083 : CertTree := (.conflictDup 0 4 5 8)
theorem t179083_ok : checkTreeNode 12 85 13 [1,6,8,10,11,9,12,4,0,3,2] [] [] t179083 = true := by
  decide +kernel
def t179082 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179082_ok : checkTreeNode 12 85 13 [1,6,8,10,11,9,0,4,0,3,2] [12] [] t179082 = true := by
  decide +kernel
def t179081 : CertTree := (.conflictDup 0 3 8 10)
theorem t179081_ok : checkTreeNode 12 85 13 [1,6,8,10,9,11,0,4,12,3,2] [] [] t179081 = true := by
  decide +kernel
def t179080 : CertTree := (.conflictDup 2 5 5 8)
theorem t179080_ok : checkTreeNode 12 85 13 [1,6,8,10,9,11,12,4,0,3,2] [] [] t179080 = true := by
  decide +kernel
def t179079 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179079_ok : checkTreeNode 12 85 13 [1,6,8,10,9,11,0,4,0,3,2] [12] [] t179079 = true := by
  decide +kernel
def t179078 : CertTree := (.conflictDup 2 4 8 11)
theorem t179078_ok : checkTreeNode 12 85 13 [1,6,8,9,11,10,0,4,12,3,2] [] [] t179078 = true := by
  decide +kernel
def t179077 : CertTree := (.branch false t198341 [(8,t198342)])
theorem t179077_ok : checkTreeNode 12 85 13 [1,6,8,9,11,10,12,4,0,3,2] [] [] t179077 = true := by
  dsimp only [t179077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198341_ok,t198342_ok]
  decide +kernel
def t179076 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179076_ok : checkTreeNode 12 85 13 [1,6,8,9,11,10,0,4,0,3,2] [12] [] t179076 = true := by
  decide +kernel
def t179075 : CertTree := (.conflictDup 2 4 8 11)
theorem t179075_ok : checkTreeNode 12 85 13 [1,6,8,9,10,11,0,4,12,3,2] [] [] t179075 = true := by
  decide +kernel
def t179074 : CertTree := (.conflictDup 2 5 5 8)
theorem t179074_ok : checkTreeNode 12 85 13 [1,6,8,9,10,11,12,4,0,3,2] [] [] t179074 = true := by
  decide +kernel
def t179073 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t179073_ok : checkTreeNode 12 85 13 [1,6,8,9,10,11,0,4,0,3,2] [12] [] t179073 = true := by
  decide +kernel
def t178610 : CertTree := (.advance 8 11 t198019)
theorem t178610_ok : checkTreeNode 12 85 13 [1,6,0,10,9,0,4,12,8,3,2] [] [] t178610 = true := by
  dsimp only [t178610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198019_ok]
  decide +kernel
def t178609 : CertTree := (.advance 8 11 t198018)
theorem t178609_ok : checkTreeNode 12 85 13 [1,6,0,10,9,12,4,0,8,3,2] [] [] t178609 = true := by
  dsimp only [t178609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198018_ok]
  decide +kernel
def t178608 : CertTree := (.conflictDup 0 3 3 5)
theorem t178608_ok : checkTreeNode 12 85 13 [1,6,12,10,9,0,4,0,8,3,2] [] [] t178608 = true := by
  decide +kernel
def t178607 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t178607_ok : checkTreeNode 12 85 13 [1,6,0,10,9,0,4,0,8,3,2] [12] [] t178607 = true := by
  decide +kernel
def t178606 : CertTree := (.conflictDup 1 3 6 8)
theorem t178606_ok : checkTreeNode 12 85 13 [1,6,10,0,9,0,4,12,8,3,2] [] [] t178606 = true := by
  decide +kernel
def t178605 : CertTree := (.conflictDup 1 3 5 7)
theorem t178605_ok : checkTreeNode 12 85 13 [1,6,10,0,9,12,4,0,8,3,2] [] [] t178605 = true := by
  decide +kernel
def t178604 : CertTree := (.advance 8 11 t198017)
theorem t178604_ok : checkTreeNode 12 85 13 [1,6,10,12,9,0,4,0,8,3,2] [] [] t178604 = true := by
  dsimp only [t178604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198017_ok]
  decide +kernel
def t178603 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t178603_ok : checkTreeNode 12 85 13 [1,6,10,0,9,0,4,0,8,3,2] [12] [] t178603 = true := by
  decide +kernel
def t178602 : CertTree := (.advance 8 11 t198016)
theorem t178602_ok : checkTreeNode 12 85 13 [1,6,0,9,10,0,4,12,8,3,2] [] [] t178602 = true := by
  dsimp only [t178602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198016_ok]
  decide +kernel
def t178601 : CertTree := (.advance 8 11 t198015)
theorem t178601_ok : checkTreeNode 12 85 13 [1,6,0,9,10,12,4,0,8,3,2] [] [] t178601 = true := by
  dsimp only [t178601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198015_ok]
  decide +kernel
def t178600 : CertTree := (.conflictDup 0 3 3 5)
theorem t178600_ok : checkTreeNode 12 85 13 [1,6,12,9,10,0,4,0,8,3,2] [] [] t178600 = true := by
  decide +kernel
def t178599 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t178599_ok : checkTreeNode 12 85 13 [1,6,0,9,10,0,4,0,8,3,2] [12] [] t178599 = true := by
  decide +kernel
def t178598 : CertTree := (.advance 5 7 t198014)
theorem t178598_ok : checkTreeNode 12 85 13 [1,6,11,0,10,9,4,8,0,3,2] [] [] t178598 = true := by
  dsimp only [t178598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198014_ok]
  decide +kernel
def t178597 : CertTree := (.advance 5 7 t198013)
theorem t178597_ok : checkTreeNode 12 85 13 [1,6,10,0,11,9,4,8,0,3,2] [] [] t178597 = true := by
  dsimp only [t178597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198013_ok]
  decide +kernel
def t178596 : CertTree := (.branch false t198010 [(2,t198011),(8,t198012)])
theorem t178596_ok : checkTreeNode 12 85 13 [1,6,0,11,9,10,4,8,0,3,2] [] [] t178596 = true := by
  dsimp only [t178596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198010_ok,t198011_ok,t198012_ok]
  decide +kernel
def t178595 : CertTree := (.branch false t198007 [(3,t198008),(8,t198009)])
theorem t178595_ok : checkTreeNode 12 85 13 [1,6,11,0,9,10,4,8,0,3,2] [] [] t178595 = true := by
  dsimp only [t178595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198007_ok,t198008_ok,t198009_ok]
  decide +kernel
def t178594 : CertTree := (.branch false t198004 [(2,t198005),(8,t198006)])
theorem t178594_ok : checkTreeNode 12 85 13 [1,6,0,10,9,11,4,8,0,3,2] [] [] t178594 = true := by
  dsimp only [t178594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198004_ok,t198005_ok,t198006_ok]
  decide +kernel
def t178593 : CertTree := (.branch false t198001 [(5,t198002),(8,t198003)])
theorem t178593_ok : checkTreeNode 12 85 13 [1,6,11,10,9,0,4,8,0,3,2] [] [] t178593 = true := by
  dsimp only [t178593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198001_ok,t198002_ok,t198003_ok]
  decide +kernel
def t178592 : CertTree := (.branch false t197998 [(3,t197999),(8,t198000)])
theorem t178592_ok : checkTreeNode 12 85 13 [1,6,10,0,9,11,4,8,0,3,2] [] [] t178592 = true := by
  dsimp only [t178592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197998_ok,t197999_ok,t198000_ok]
  decide +kernel
def t178591 : CertTree := (.branch false t197995 [(5,t197996),(8,t197997)])
theorem t178591_ok : checkTreeNode 12 85 13 [1,6,10,11,9,0,4,8,0,3,2] [] [] t178591 = true := by
  dsimp only [t178591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197995_ok,t197996_ok,t197997_ok]
  decide +kernel
def t178590 : CertTree := (.branch false t197992 [(2,t197993),(8,t197994)])
theorem t178590_ok : checkTreeNode 12 85 13 [1,6,0,9,11,10,4,8,0,3,2] [] [] t178590 = true := by
  dsimp only [t178590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197992_ok,t197993_ok,t197994_ok]
  decide +kernel
def t178589 : CertTree := (.branch false t197989 [(4,t197990),(8,t197991)])
theorem t178589_ok : checkTreeNode 12 85 13 [1,6,11,9,0,10,4,8,0,3,2] [] [] t178589 = true := by
  dsimp only [t178589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197989_ok,t197990_ok,t197991_ok]
  decide +kernel
def t178588 : CertTree := (.branch false t197986 [(2,t197987),(8,t197988)])
theorem t178588_ok : checkTreeNode 12 85 13 [1,6,0,9,10,11,4,8,0,3,2] [] [] t178588 = true := by
  dsimp only [t178588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197986_ok,t197987_ok,t197988_ok]
  decide +kernel
def t178587 : CertTree := (.branch false t197983 [(5,t197984),(8,t197985)])
theorem t178587_ok : checkTreeNode 12 85 13 [1,6,11,9,10,0,4,8,0,3,2] [] [] t178587 = true := by
  dsimp only [t178587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197983_ok,t197984_ok,t197985_ok]
  decide +kernel
def t178586 : CertTree := (.branch false t197980 [(4,t197981),(8,t197982)])
theorem t178586_ok : checkTreeNode 12 85 13 [1,6,10,9,0,11,4,8,0,3,2] [] [] t178586 = true := by
  dsimp only [t178586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197980_ok,t197981_ok,t197982_ok]
  decide +kernel
def t178585 : CertTree := (.branch false t197977 [(5,t197978),(8,t197979)])
theorem t178585_ok : checkTreeNode 12 85 13 [1,6,10,9,11,0,4,8,0,3,2] [] [] t178585 = true := by
  dsimp only [t178585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197977_ok,t197978_ok,t197979_ok]
  decide +kernel
def t178584 : CertTree := (.branch false t197974 [(3,t197975),(8,t197976)])
theorem t178584_ok : checkTreeNode 12 85 13 [1,6,9,0,11,10,4,8,0,3,2] [] [] t178584 = true := by
  dsimp only [t178584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197974_ok,t197975_ok,t197976_ok]
  decide +kernel
def t178583 : CertTree := (.branch false t197971 [(4,t197972),(8,t197973)])
theorem t178583_ok : checkTreeNode 12 85 13 [1,6,9,11,0,10,4,8,0,3,2] [] [] t178583 = true := by
  dsimp only [t178583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197971_ok,t197972_ok,t197973_ok]
  decide +kernel
def t178582 : CertTree := (.branch false t197968 [(5,t197969),(8,t197970)])
theorem t178582_ok : checkTreeNode 12 85 13 [1,6,9,11,10,0,4,8,0,3,2] [] [] t178582 = true := by
  dsimp only [t178582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197968_ok,t197969_ok,t197970_ok]
  decide +kernel
def t178581 : CertTree := (.branch false t197965 [(5,t197966),(8,t197967)])
theorem t178581_ok : checkTreeNode 12 85 13 [1,6,9,10,11,0,4,8,0,3,2] [] [] t178581 = true := by
  dsimp only [t178581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197965_ok,t197966_ok,t197967_ok]
  decide +kernel
def t146501 : CertTree := (.conflictDup 1 3 8 10)
theorem t146501_ok : checkTreeNode 12 85 12 [1,6,8,0,0,10,9,4,11,3,2] [] [] t146501 = true := by
  decide +kernel
def t146500 : CertTree := (.branch false t179094 [(3,t179095),(8,t179096)])
theorem t146500_ok : checkTreeNode 12 85 12 [1,6,8,0,11,10,9,4,0,3,2] [] [] t146500 = true := by
  dsimp only [t146500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179094_ok,t179095_ok,t179096_ok]
  decide +kernel
def t146499 : CertTree := (.conflictDup 2 4 5 7)
theorem t146499_ok : checkTreeNode 12 85 12 [1,6,8,11,0,10,9,4,0,3,2] [] [] t146499 = true := by
  decide +kernel
def t146498 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t146498_ok : checkTreeNode 12 85 12 [1,6,8,0,0,10,9,4,0,3,2] [11] [] t146498 = true := by
  decide +kernel
def t146497 : CertTree := (.conflictDup 1 3 8 10)
theorem t146497_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,9,4,11,3,2] [] [] t146497 = true := by
  decide +kernel
def t146496 : CertTree := (.branch false t179091 [(3,t179092),(8,t179093)])
theorem t146496_ok : checkTreeNode 12 85 12 [1,6,8,0,10,11,9,4,0,3,2] [] [] t146496 = true := by
  dsimp only [t146496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179091_ok,t179092_ok,t179093_ok]
  decide +kernel
def t146495 : CertTree := (.branch false t179088 [(5,t179089),(8,t179090)])
theorem t146495_ok : checkTreeNode 12 85 12 [1,6,8,11,10,0,9,4,0,3,2] [] [] t146495 = true := by
  dsimp only [t146495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179088_ok,t179089_ok,t179090_ok]
  decide +kernel
def t146494 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t146494_ok : checkTreeNode 12 85 12 [1,6,8,0,10,0,9,4,0,3,2] [11] [] t146494 = true := by
  decide +kernel
def t146493 : CertTree := (.conflictDup 1 3 8 10)
theorem t146493_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,9,4,11,3,2] [] [] t146493 = true := by
  decide +kernel
def t146492 : CertTree := (.conflictDup 1 4 5 8)
theorem t146492_ok : checkTreeNode 12 85 12 [1,6,8,10,0,11,9,4,0,3,2] [] [] t146492 = true := by
  decide +kernel
def t146491 : CertTree := (.branch false t179085 [(5,t179086),(8,t179087)])
theorem t146491_ok : checkTreeNode 12 85 12 [1,6,8,10,11,0,9,4,0,3,2] [] [] t146491 = true := by
  dsimp only [t146491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179085_ok,t179086_ok,t179087_ok]
  decide +kernel
def t146490 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t146490_ok : checkTreeNode 12 85 12 [1,6,8,10,0,0,9,4,0,3,2] [11] [] t146490 = true := by
  decide +kernel
def t146489 : CertTree := (.conflictDup 1 3 8 10)
theorem t146489_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,0,4,11,3,2] [] [] t146489 = true := by
  decide +kernel
def t146488 : CertTree := (.conflictDup 0 3 6 8)
theorem t146488_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,11,4,0,3,2] [] [] t146488 = true := by
  decide +kernel
def t146487 : CertTree := (.conflictDup 2 4 4 6)
theorem t146487_ok : checkTreeNode 12 85 12 [1,6,8,11,10,9,0,4,0,3,2] [] [] t146487 = true := by
  decide +kernel
def t146486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146486_ok : checkTreeNode 12 85 12 [1,6,8,0,10,9,0,4,0,3,2] [11] [] t146486 = true := by
  decide +kernel
def t146485 : CertTree := (.conflictDup 1 3 8 10)
theorem t146485_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,0,4,11,3,2] [] [] t146485 = true := by
  decide +kernel
def t146484 : CertTree := (.conflictDup 0 3 6 8)
theorem t146484_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,11,4,0,3,2] [] [] t146484 = true := by
  decide +kernel
def t146483 : CertTree := (.branch false t179082 [(6,t179083),(8,t179084)])
theorem t146483_ok : checkTreeNode 12 85 12 [1,6,8,10,11,9,0,4,0,3,2] [] [] t146483 = true := by
  dsimp only [t146483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179082_ok,t179083_ok,t179084_ok]
  decide +kernel
def t146482 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146482_ok : checkTreeNode 12 85 12 [1,6,8,10,0,9,0,4,0,3,2] [11] [] t146482 = true := by
  decide +kernel
def t146481 : CertTree := (.conflictDup 1 3 8 10)
theorem t146481_ok : checkTreeNode 12 85 12 [1,6,8,0,9,10,0,4,11,3,2] [] [] t146481 = true := by
  decide +kernel
def t146480 : CertTree := (.conflictDup 0 3 6 8)
theorem t146480_ok : checkTreeNode 12 85 12 [1,6,8,0,9,10,11,4,0,3,2] [] [] t146480 = true := by
  decide +kernel
def t146479 : CertTree := (.conflictDup 2 4 4 6)
theorem t146479_ok : checkTreeNode 12 85 12 [1,6,8,11,9,10,0,4,0,3,2] [] [] t146479 = true := by
  decide +kernel
def t146478 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t146478_ok : checkTreeNode 12 85 12 [1,6,8,0,9,10,0,4,0,3,2] [11] [] t146478 = true := by
  decide +kernel
def t146477 : CertTree := (.conflictDup 1 3 8 10)
theorem t146477_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,0,4,11,3,2] [] [] t146477 = true := by
  decide +kernel
def t146476 : CertTree := (.conflictDup 0 3 6 8)
theorem t146476_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,11,4,0,3,2] [] [] t146476 = true := by
  decide +kernel
def t146475 : CertTree := (.branch false t179079 [(6,t179080),(8,t179081)])
theorem t146475_ok : checkTreeNode 12 85 12 [1,6,8,10,9,11,0,4,0,3,2] [] [] t146475 = true := by
  dsimp only [t146475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179079_ok,t179080_ok,t179081_ok]
  decide +kernel
def t146474 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146474_ok : checkTreeNode 12 85 12 [1,6,8,10,9,0,0,4,0,3,2] [11] [] t146474 = true := by
  decide +kernel
def t146473 : CertTree := (.conflictDup 1 3 8 10)
theorem t146473_ok : checkTreeNode 12 85 12 [1,6,8,9,0,10,0,4,11,3,2] [] [] t146473 = true := by
  decide +kernel
def t146472 : CertTree := (.conflictDup 0 3 6 8)
theorem t146472_ok : checkTreeNode 12 85 12 [1,6,8,9,0,10,11,4,0,3,2] [] [] t146472 = true := by
  decide +kernel
def t146471 : CertTree := (.branch false t179076 [(6,t179077),(8,t179078)])
theorem t146471_ok : checkTreeNode 12 85 12 [1,6,8,9,11,10,0,4,0,3,2] [] [] t146471 = true := by
  dsimp only [t146471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179076_ok,t179077_ok,t179078_ok]
  decide +kernel
def t146470 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t146470_ok : checkTreeNode 12 85 12 [1,6,8,9,0,10,0,4,0,3,2] [11] [] t146470 = true := by
  decide +kernel
def t146469 : CertTree := (.conflictDup 1 3 8 10)
theorem t146469_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,0,4,11,3,2] [] [] t146469 = true := by
  decide +kernel
def t146468 : CertTree := (.conflictDup 0 3 6 8)
theorem t146468_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,11,4,0,3,2] [] [] t146468 = true := by
  decide +kernel
def t146467 : CertTree := (.branch false t179073 [(6,t179074),(8,t179075)])
theorem t146467_ok : checkTreeNode 12 85 12 [1,6,8,9,10,11,0,4,0,3,2] [] [] t146467 = true := by
  dsimp only [t146467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179073_ok,t179074_ok,t179075_ok]
  decide +kernel
def t146466 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t146466_ok : checkTreeNode 12 85 12 [1,6,8,9,10,0,0,4,0,3,2] [11] [] t146466 = true := by
  decide +kernel
def t145999 : CertTree := (.branch false t178607 [(2,t178608),(5,t178609),(7,t178610)])
theorem t145999_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,4,0,8,3,2] [] [] t145999 = true := by
  dsimp only [t145999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178607_ok,t178608_ok,t178609_ok,t178610_ok]
  decide +kernel
def t145998 : CertTree := (.branch false t178603 [(3,t178604),(5,t178605),(7,t178606)])
theorem t145998_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,4,0,8,3,2] [] [] t145998 = true := by
  dsimp only [t145998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178603_ok,t178604_ok,t178605_ok,t178606_ok]
  decide +kernel
def t145997 : CertTree := (.branch false t178599 [(2,t178600),(5,t178601),(7,t178602)])
theorem t145997_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,4,0,8,3,2] [] [] t145997 = true := by
  dsimp only [t145997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178599_ok,t178600_ok,t178601_ok,t178602_ok]
  decide +kernel
def t145996 : CertTree := (.conflictDup 4 6 7 9)
theorem t145996_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,4,8,11,3,2] [] [] t145996 = true := by
  decide +kernel
def t145995 : CertTree := (.conflictDup 3 5 5 8)
theorem t145995_ok : checkTreeNode 12 85 12 [1,6,0,11,10,9,4,8,0,3,2] [] [] t145995 = true := by
  decide +kernel
def t145994 : CertTree := (.advance 6 8 t178598)
theorem t145994_ok : checkTreeNode 12 85 12 [1,6,11,0,10,9,4,8,0,3,2] [] [] t145994 = true := by
  dsimp only [t145994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178598_ok]
  decide +kernel
def t145993 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145993_ok : checkTreeNode 12 85 12 [1,6,0,0,10,9,4,8,0,3,2] [11] [] t145993 = true := by
  decide +kernel
def t145992 : CertTree := (.dual 10 [(1,p 0x2239482c418820c2),(2,p 0x529418c6)] [])
theorem t145992_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,4,8,11,3,2] [] [] t145992 = true := by
  decide +kernel
def t145991 : CertTree := (.conflictDup 3 5 5 8)
theorem t145991_ok : checkTreeNode 12 85 12 [1,6,0,10,11,9,4,8,0,3,2] [] [] t145991 = true := by
  decide +kernel
def t145990 : CertTree := (.conflictDup 2 4 5 8)
theorem t145990_ok : checkTreeNode 12 85 12 [1,6,11,10,0,9,4,8,0,3,2] [] [] t145990 = true := by
  decide +kernel
def t145989 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145989_ok : checkTreeNode 12 85 12 [1,6,0,10,0,9,4,8,0,3,2] [11] [] t145989 = true := by
  decide +kernel
def t145988 : CertTree := (.conflictDup 1 3 8 11)
theorem t145988_ok : checkTreeNode 12 85 12 [1,6,10,0,0,9,4,8,11,3,2] [] [] t145988 = true := by
  decide +kernel
def t145987 : CertTree := (.advance 6 8 t178597)
theorem t145987_ok : checkTreeNode 12 85 12 [1,6,10,0,11,9,4,8,0,3,2] [] [] t145987 = true := by
  dsimp only [t145987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178597_ok]
  decide +kernel
def t145986 : CertTree := (.conflictDup 2 4 5 8)
theorem t145986_ok : checkTreeNode 12 85 12 [1,6,10,11,0,9,4,8,0,3,2] [] [] t145986 = true := by
  decide +kernel
def t145985 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145985_ok : checkTreeNode 12 85 12 [1,6,10,0,0,9,4,8,0,3,2] [11] [] t145985 = true := by
  decide +kernel
def t145984 : CertTree := (.conflictDup 5 7 8 10)
theorem t145984_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,4,8,11,3,2] [] [] t145984 = true := by
  decide +kernel
def t145983 : CertTree := (.advance 6 8 t178596)
theorem t145983_ok : checkTreeNode 12 85 12 [1,6,0,11,9,10,4,8,0,3,2] [] [] t145983 = true := by
  dsimp only [t145983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178596_ok]
  decide +kernel
def t145982 : CertTree := (.advance 6 8 t178595)
theorem t145982_ok : checkTreeNode 12 85 12 [1,6,11,0,9,10,4,8,0,3,2] [] [] t145982 = true := by
  dsimp only [t145982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178595_ok]
  decide +kernel
def t145981 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t145981_ok : checkTreeNode 12 85 12 [1,6,0,0,9,10,4,8,0,3,2] [11] [] t145981 = true := by
  decide +kernel
def t145980 : CertTree := (.conflictDup 3 5 7 9)
theorem t145980_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,4,8,11,3,2] [] [] t145980 = true := by
  decide +kernel
def t145979 : CertTree := (.advance 6 8 t178594)
theorem t145979_ok : checkTreeNode 12 85 12 [1,6,0,10,9,11,4,8,0,3,2] [] [] t145979 = true := by
  dsimp only [t145979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178594_ok]
  decide +kernel
def t145978 : CertTree := (.advance 6 8 t178593)
theorem t145978_ok : checkTreeNode 12 85 12 [1,6,11,10,9,0,4,8,0,3,2] [] [] t145978 = true := by
  dsimp only [t145978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178593_ok]
  decide +kernel
def t145977 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145977_ok : checkTreeNode 12 85 12 [1,6,0,10,9,0,4,8,0,3,2] [11] [] t145977 = true := by
  decide +kernel
def t145976 : CertTree := (.conflictDup 1 3 8 11)
theorem t145976_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,4,8,11,3,2] [] [] t145976 = true := by
  decide +kernel
def t145975 : CertTree := (.advance 6 8 t178592)
theorem t145975_ok : checkTreeNode 12 85 12 [1,6,10,0,9,11,4,8,0,3,2] [] [] t145975 = true := by
  dsimp only [t145975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178592_ok]
  decide +kernel
def t145974 : CertTree := (.advance 6 8 t178591)
theorem t145974_ok : checkTreeNode 12 85 12 [1,6,10,11,9,0,4,8,0,3,2] [] [] t145974 = true := by
  dsimp only [t145974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178591_ok]
  decide +kernel
def t145973 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145973_ok : checkTreeNode 12 85 12 [1,6,10,0,9,0,4,8,0,3,2] [11] [] t145973 = true := by
  decide +kernel
def t145972 : CertTree := (.conflictDup 5 7 8 10)
theorem t145972_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,4,8,11,3,2] [] [] t145972 = true := by
  decide +kernel
def t145971 : CertTree := (.advance 6 8 t178590)
theorem t145971_ok : checkTreeNode 12 85 12 [1,6,0,9,11,10,4,8,0,3,2] [] [] t145971 = true := by
  dsimp only [t145971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178590_ok]
  decide +kernel
def t145970 : CertTree := (.advance 6 8 t178589)
theorem t145970_ok : checkTreeNode 12 85 12 [1,6,11,9,0,10,4,8,0,3,2] [] [] t145970 = true := by
  dsimp only [t145970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178589_ok]
  decide +kernel
def t145969 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t145969_ok : checkTreeNode 12 85 12 [1,6,0,9,0,10,4,8,0,3,2] [11] [] t145969 = true := by
  decide +kernel
def t145968 : CertTree := (.conflictDup 3 5 7 9)
theorem t145968_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,4,8,11,3,2] [] [] t145968 = true := by
  decide +kernel
def t145967 : CertTree := (.advance 6 8 t178588)
theorem t145967_ok : checkTreeNode 12 85 12 [1,6,0,9,10,11,4,8,0,3,2] [] [] t145967 = true := by
  dsimp only [t145967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178588_ok]
  decide +kernel
def t145966 : CertTree := (.advance 6 8 t178587)
theorem t145966_ok : checkTreeNode 12 85 12 [1,6,11,9,10,0,4,8,0,3,2] [] [] t145966 = true := by
  dsimp only [t145966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178587_ok]
  decide +kernel
def t145965 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t145965_ok : checkTreeNode 12 85 12 [1,6,0,9,10,0,4,8,0,3,2] [11] [] t145965 = true := by
  decide +kernel
def t145964 : CertTree := (.conflictDup 1 3 8 11)
theorem t145964_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,4,8,11,3,2] [] [] t145964 = true := by
  decide +kernel
def t145963 : CertTree := (.advance 6 8 t178586)
theorem t145963_ok : checkTreeNode 12 85 12 [1,6,10,9,0,11,4,8,0,3,2] [] [] t145963 = true := by
  dsimp only [t145963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178586_ok]
  decide +kernel
def t145962 : CertTree := (.advance 6 8 t178585)
theorem t145962_ok : checkTreeNode 12 85 12 [1,6,10,9,11,0,4,8,0,3,2] [] [] t145962 = true := by
  dsimp only [t145962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178585_ok]
  decide +kernel
def t145961 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t145961_ok : checkTreeNode 12 85 12 [1,6,10,9,0,0,4,8,0,3,2] [11] [] t145961 = true := by
  decide +kernel
def t145960 : CertTree := (.conflictDup 0 3 8 11)
theorem t145960_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,4,8,11,3,2] [] [] t145960 = true := by
  decide +kernel
def t145959 : CertTree := (.advance 6 8 t178584)
theorem t145959_ok : checkTreeNode 12 85 12 [1,6,9,0,11,10,4,8,0,3,2] [] [] t145959 = true := by
  dsimp only [t145959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178584_ok]
  decide +kernel
def t145958 : CertTree := (.advance 6 8 t178583)
theorem t145958_ok : checkTreeNode 12 85 12 [1,6,9,11,0,10,4,8,0,3,2] [] [] t145958 = true := by
  dsimp only [t145958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178583_ok]
  decide +kernel
def t145957 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t145957_ok : checkTreeNode 12 85 12 [1,6,9,0,0,10,4,8,0,3,2] [11] [] t145957 = true := by
  decide +kernel
def t145956 : CertTree := (.conflictDup 0 3 8 11)
theorem t145956_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,4,8,11,3,2] [] [] t145956 = true := by
  decide +kernel
def t145955 : CertTree := (.conflictDup 1 3 5 7)
theorem t145955_ok : checkTreeNode 12 85 12 [1,6,9,0,10,11,4,8,0,3,2] [] [] t145955 = true := by
  decide +kernel
def t145954 : CertTree := (.advance 6 8 t178582)
theorem t145954_ok : checkTreeNode 12 85 12 [1,6,9,11,10,0,4,8,0,3,2] [] [] t145954 = true := by
  dsimp only [t145954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178582_ok]
  decide +kernel
def t145953 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t145953_ok : checkTreeNode 12 85 12 [1,6,9,0,10,0,4,8,0,3,2] [11] [] t145953 = true := by
  decide +kernel
def t145952 : CertTree := (.conflictDup 0 3 8 11)
theorem t145952_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,4,8,11,3,2] [] [] t145952 = true := by
  decide +kernel
def t145951 : CertTree := (.conflictDup 1 3 5 7)
theorem t145951_ok : checkTreeNode 12 85 12 [1,6,9,10,0,11,4,8,0,3,2] [] [] t145951 = true := by
  decide +kernel
def t145950 : CertTree := (.advance 6 8 t178581)
theorem t145950_ok : checkTreeNode 12 85 12 [1,6,9,10,11,0,4,8,0,3,2] [] [] t145950 = true := by
  dsimp only [t145950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178581_ok]
  decide +kernel
def t145949 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t145949_ok : checkTreeNode 12 85 12 [1,6,9,10,0,0,4,8,0,3,2] [11] [] t145949 = true := by
  decide +kernel
def t106728 : CertTree := (.conflictDup 0 3 8 11)
theorem t106728_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,9,4,10,3,2] [] [] t106728 = true := by
  decide +kernel
def t106727 : CertTree := (.branch false t146498 [(3,t146499),(4,t146500),(8,t146501)])
theorem t106727_ok : checkTreeNode 12 85 11 [1,6,8,0,0,10,9,4,0,3,2] [] [] t106727 = true := by
  dsimp only [t106727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146498_ok,t146499_ok,t146500_ok,t146501_ok]
  decide +kernel
def t106726 : CertTree := (.branch false t146494 [(3,t146495),(5,t146496),(8,t146497)])
theorem t106726_ok : checkTreeNode 12 85 11 [1,6,8,0,10,0,9,4,0,3,2] [] [] t106726 = true := by
  dsimp only [t106726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146494_ok,t146495_ok,t146496_ok,t146497_ok]
  decide +kernel
def t106725 : CertTree := (.branch false t146490 [(4,t146491),(5,t146492),(8,t146493)])
theorem t106725_ok : checkTreeNode 12 85 11 [1,6,8,10,0,0,9,4,0,3,2] [] [] t106725 = true := by
  dsimp only [t106725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146490_ok,t146491_ok,t146492_ok,t146493_ok]
  decide +kernel
def t106724 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t106724_ok : checkTreeNode 12 85 11 [1,6,8,0,0,0,9,4,0,3,2] [10] [] t106724 = true := by
  decide +kernel
def t106723 : CertTree := (.conflictDup 0 3 8 11)
theorem t106723_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,0,4,10,3,2] [] [] t106723 = true := by
  decide +kernel
def t106722 : CertTree := (.conflictDup 1 3 6 8)
theorem t106722_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,10,4,0,3,2] [] [] t106722 = true := by
  decide +kernel
def t106721 : CertTree := (.branch false t146486 [(3,t146487),(6,t146488),(8,t146489)])
theorem t106721_ok : checkTreeNode 12 85 11 [1,6,8,0,10,9,0,4,0,3,2] [] [] t106721 = true := by
  dsimp only [t106721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146486_ok,t146487_ok,t146488_ok,t146489_ok]
  decide +kernel
def t106720 : CertTree := (.branch false t146482 [(4,t146483),(6,t146484),(8,t146485)])
theorem t106720_ok : checkTreeNode 12 85 11 [1,6,8,10,0,9,0,4,0,3,2] [] [] t106720 = true := by
  dsimp only [t106720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146482_ok,t146483_ok,t146484_ok,t146485_ok]
  decide +kernel
def t106719 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106719_ok : checkTreeNode 12 85 11 [1,6,8,0,0,9,0,4,0,3,2] [10] [] t106719 = true := by
  decide +kernel
def t106718 : CertTree := (.conflictDup 0 3 8 11)
theorem t106718_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,0,4,10,3,2] [] [] t106718 = true := by
  decide +kernel
def t106717 : CertTree := (.conflictDup 1 3 6 8)
theorem t106717_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,10,4,0,3,2] [] [] t106717 = true := by
  decide +kernel
def t106716 : CertTree := (.branch false t146478 [(3,t146479),(6,t146480),(8,t146481)])
theorem t106716_ok : checkTreeNode 12 85 11 [1,6,8,0,9,10,0,4,0,3,2] [] [] t106716 = true := by
  dsimp only [t106716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146478_ok,t146479_ok,t146480_ok,t146481_ok]
  decide +kernel
def t106715 : CertTree := (.branch false t146474 [(5,t146475),(6,t146476),(8,t146477)])
theorem t106715_ok : checkTreeNode 12 85 11 [1,6,8,10,9,0,0,4,0,3,2] [] [] t106715 = true := by
  dsimp only [t106715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146474_ok,t146475_ok,t146476_ok,t146477_ok]
  decide +kernel
def t106714 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t106714_ok : checkTreeNode 12 85 11 [1,6,8,0,9,0,0,4,0,3,2] [10] [] t106714 = true := by
  decide +kernel
def t106713 : CertTree := (.conflictDup 0 3 8 11)
theorem t106713_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,0,4,10,3,2] [] [] t106713 = true := by
  decide +kernel
def t106712 : CertTree := (.conflictDup 1 3 6 8)
theorem t106712_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,10,4,0,3,2] [] [] t106712 = true := by
  decide +kernel
def t106711 : CertTree := (.branch false t146470 [(4,t146471),(6,t146472),(8,t146473)])
theorem t106711_ok : checkTreeNode 12 85 11 [1,6,8,9,0,10,0,4,0,3,2] [] [] t106711 = true := by
  dsimp only [t106711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146470_ok,t146471_ok,t146472_ok,t146473_ok]
  decide +kernel
def t106710 : CertTree := (.branch false t146466 [(5,t146467),(6,t146468),(8,t146469)])
theorem t106710_ok : checkTreeNode 12 85 11 [1,6,8,9,10,0,0,4,0,3,2] [] [] t106710 = true := by
  dsimp only [t106710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146466_ok,t146467_ok,t146468_ok,t146469_ok]
  decide +kernel
def t106709 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t106709_ok : checkTreeNode 12 85 11 [1,6,8,9,0,0,0,4,0,3,2] [10] [] t106709 = true := by
  decide +kernel
def t106337 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t106337_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,4,10,8,3,2] [] [] t106337 = true := by
  decide +kernel
def t106336 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t106336_ok : checkTreeNode 12 85 11 [1,6,0,0,9,10,4,0,8,3,2] [] [] t106336 = true := by
  decide +kernel
def t106335 : CertTree := (.advance 8 10 t145999)
theorem t106335_ok : checkTreeNode 12 85 11 [1,6,0,10,9,0,4,0,8,3,2] [] [] t106335 = true := by
  dsimp only [t106335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145999_ok]
  decide +kernel
def t106334 : CertTree := (.advance 8 10 t145998)
theorem t106334_ok : checkTreeNode 12 85 11 [1,6,10,0,9,0,4,0,8,3,2] [] [] t106334 = true := by
  dsimp only [t106334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145998_ok]
  decide +kernel
def t106333 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t106333_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,4,0,8,3,2] [10] [] t106333 = true := by
  decide +kernel
def t106332 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t106332_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,4,10,8,3,2] [] [] t106332 = true := by
  decide +kernel
def t106331 : CertTree := (.dual 1 [(1,p 0x10840529418c6)] [])
theorem t106331_ok : checkTreeNode 12 85 11 [1,6,0,9,0,10,4,0,8,3,2] [] [] t106331 = true := by
  decide +kernel
def t106330 : CertTree := (.advance 8 10 t145997)
theorem t106330_ok : checkTreeNode 12 85 11 [1,6,0,9,10,0,4,0,8,3,2] [] [] t106330 = true := by
  dsimp only [t106330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145997_ok]
  decide +kernel
def t106329 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t106329_ok : checkTreeNode 12 85 11 [1,6,10,9,0,0,4,0,8,3,2] [] [] t106329 = true := by
  decide +kernel
def t106328 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t106328_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,4,0,8,3,2] [10] [] t106328 = true := by
  decide +kernel
def t106327 : CertTree := (.conflictDup 5 7 8 10)
theorem t106327_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,4,8,10,3,2] [] [] t106327 = true := by
  decide +kernel
def t106326 : CertTree := (.branch false t145993 [(2,t145994),(3,t145995),(8,t145996)])
theorem t106326_ok : checkTreeNode 12 85 11 [1,6,0,0,10,9,4,8,0,3,2] [] [] t106326 = true := by
  dsimp only [t106326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145993_ok,t145994_ok,t145995_ok,t145996_ok]
  decide +kernel
def t106325 : CertTree := (.branch false t145989 [(2,t145990),(4,t145991),(8,t145992)])
theorem t106325_ok : checkTreeNode 12 85 11 [1,6,0,10,0,9,4,8,0,3,2] [] [] t106325 = true := by
  dsimp only [t106325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145989_ok,t145990_ok,t145991_ok,t145992_ok]
  decide +kernel
def t106324 : CertTree := (.branch false t145985 [(3,t145986),(4,t145987),(8,t145988)])
theorem t106324_ok : checkTreeNode 12 85 11 [1,6,10,0,0,9,4,8,0,3,2] [] [] t106324 = true := by
  dsimp only [t106324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145985_ok,t145986_ok,t145987_ok,t145988_ok]
  decide +kernel
def t106323 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t106323_ok : checkTreeNode 12 85 11 [1,6,0,0,0,9,4,8,0,3,2] [10] [] t106323 = true := by
  decide +kernel
def t106322 : CertTree := (.dual 10001 [(833,p 0x890628d2c418820c2),(834,p 0x88e628b2c318818c2)] [])
theorem t106322_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,4,8,10,3,2] [] [] t106322 = true := by
  decide +kernel
def t106321 : CertTree := (.branch false t145981 [(2,t145982),(3,t145983),(8,t145984)])
theorem t106321_ok : checkTreeNode 12 85 11 [1,6,0,0,9,10,4,8,0,3,2] [] [] t106321 = true := by
  dsimp only [t106321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145981_ok,t145982_ok,t145983_ok,t145984_ok]
  decide +kernel
def t106320 : CertTree := (.branch false t145977 [(2,t145978),(5,t145979),(8,t145980)])
theorem t106320_ok : checkTreeNode 12 85 11 [1,6,0,10,9,0,4,8,0,3,2] [] [] t106320 = true := by
  dsimp only [t106320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145977_ok,t145978_ok,t145979_ok,t145980_ok]
  decide +kernel
def t106319 : CertTree := (.branch false t145973 [(3,t145974),(5,t145975),(8,t145976)])
theorem t106319_ok : checkTreeNode 12 85 11 [1,6,10,0,9,0,4,8,0,3,2] [] [] t106319 = true := by
  dsimp only [t106319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145973_ok,t145974_ok,t145975_ok,t145976_ok]
  decide +kernel
def t106318 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t106318_ok : checkTreeNode 12 85 11 [1,6,0,0,9,0,4,8,0,3,2] [10] [] t106318 = true := by
  decide +kernel
def t106317 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t106317_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,4,8,10,3,2] [] [] t106317 = true := by
  decide +kernel
def t106316 : CertTree := (.branch false t145969 [(2,t145970),(4,t145971),(8,t145972)])
theorem t106316_ok : checkTreeNode 12 85 11 [1,6,0,9,0,10,4,8,0,3,2] [] [] t106316 = true := by
  dsimp only [t106316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145969_ok,t145970_ok,t145971_ok,t145972_ok]
  decide +kernel
def t106315 : CertTree := (.branch false t145965 [(2,t145966),(5,t145967),(8,t145968)])
theorem t106315_ok : checkTreeNode 12 85 11 [1,6,0,9,10,0,4,8,0,3,2] [] [] t106315 = true := by
  dsimp only [t106315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145965_ok,t145966_ok,t145967_ok,t145968_ok]
  decide +kernel
def t106314 : CertTree := (.branch false t145961 [(4,t145962),(5,t145963),(8,t145964)])
theorem t106314_ok : checkTreeNode 12 85 11 [1,6,10,9,0,0,4,8,0,3,2] [] [] t106314 = true := by
  dsimp only [t106314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145961_ok,t145962_ok,t145963_ok,t145964_ok]
  decide +kernel
def t106313 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106313_ok : checkTreeNode 12 85 11 [1,6,0,9,0,0,4,8,0,3,2] [10] [] t106313 = true := by
  decide +kernel
def t106312 : CertTree := (.conflictDup 1 3 8 11)
theorem t106312_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,4,8,10,3,2] [] [] t106312 = true := by
  decide +kernel
def t106311 : CertTree := (.branch false t145957 [(3,t145958),(4,t145959),(8,t145960)])
theorem t106311_ok : checkTreeNode 12 85 11 [1,6,9,0,0,10,4,8,0,3,2] [] [] t106311 = true := by
  dsimp only [t106311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145957_ok,t145958_ok,t145959_ok,t145960_ok]
  decide +kernel
def t106310 : CertTree := (.branch false t145953 [(3,t145954),(5,t145955),(8,t145956)])
theorem t106310_ok : checkTreeNode 12 85 11 [1,6,9,0,10,0,4,8,0,3,2] [] [] t106310 = true := by
  dsimp only [t106310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145953_ok,t145954_ok,t145955_ok,t145956_ok]
  decide +kernel
def t106309 : CertTree := (.branch false t145949 [(4,t145950),(5,t145951),(8,t145952)])
theorem t106309_ok : checkTreeNode 12 85 11 [1,6,9,10,0,0,4,8,0,3,2] [] [] t106309 = true := by
  dsimp only [t106309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145949_ok,t145950_ok,t145951_ok,t145952_ok]
  decide +kernel
def t106308 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a278c41852082902),(1,p 0xb96940949c89e68a41842082102),(2,p 0x5cb4a089e68841842082102),(3,p 0xb4a479a2908),(1,p 0x6962108)] [])
theorem t106308_ok : checkTreeNode 12 85 11 [1,6,9,0,0,0,4,8,0,3,2] [10] [] t106308 = true := by
  decide +kernel
def t68732 : CertTree := (.conflictDup 1 3 8 11)
theorem t68732_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,0,4,9,3,2] [] [] t68732 = true := by
  decide +kernel
def t68731 : CertTree := (.branch false t106724 [(3,t106725),(4,t106726),(5,t106727),(8,t106728)])
theorem t68731_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,9,4,0,3,2] [] [] t68731 = true := by
  dsimp only [t68731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106724_ok,t106725_ok,t106726_ok,t106727_ok,t106728_ok]
  decide +kernel
def t68730 : CertTree := (.branch false t106719 [(3,t106720),(4,t106721),(6,t106722),(8,t106723)])
theorem t68730_ok : checkTreeNode 12 85 10 [1,6,8,0,0,9,0,4,0,3,2] [] [] t68730 = true := by
  dsimp only [t68730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106719_ok,t106720_ok,t106721_ok,t106722_ok,t106723_ok]
  decide +kernel
def t68729 : CertTree := (.branch false t106714 [(3,t106715),(5,t106716),(6,t106717),(8,t106718)])
theorem t68729_ok : checkTreeNode 12 85 10 [1,6,8,0,9,0,0,4,0,3,2] [] [] t68729 = true := by
  dsimp only [t68729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106714_ok,t106715_ok,t106716_ok,t106717_ok,t106718_ok]
  decide +kernel
def t68728 : CertTree := (.branch false t106709 [(4,t106710),(5,t106711),(6,t106712),(8,t106713)])
theorem t68728_ok : checkTreeNode 12 85 10 [1,6,8,9,0,0,0,4,0,3,2] [] [] t68728 = true := by
  dsimp only [t68728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106709_ok,t106710_ok,t106711_ok,t106712_ok,t106713_ok]
  decide +kernel
def t68727 : CertTree := (.dual 48 [(2,p 0x172d282e9a278c41852082902),(1,p 0x172d282689e68a41842082102),(2,p 0x172d282289e68841842082102),(3,p 0x2d292279a2908),(1,p 0x1e6962108)] [])
theorem t68727_ok : checkTreeNode 12 85 10 [1,6,8,0,0,0,0,4,0,3,2] [9] [] t68727 = true := by
  decide +kernel
def t68359 : CertTree := (.conflictDup 6 8 8 11)
theorem t68359_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,4,9,8,3,2] [] [] t68359 = true := by
  decide +kernel
def t68358 : CertTree := (.conflictDup 5 7 8 11)
theorem t68358_ok : checkTreeNode 12 85 10 [1,6,0,0,0,9,4,0,8,3,2] [] [] t68358 = true := by
  decide +kernel
def t68357 : CertTree := (.branch false t106333 [(2,t106334),(3,t106335),(5,t106336),(7,t106337)])
theorem t68357_ok : checkTreeNode 12 85 10 [1,6,0,0,9,0,4,0,8,3,2] [] [] t68357 = true := by
  dsimp only [t68357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106333_ok,t106334_ok,t106335_ok,t106336_ok,t106337_ok]
  decide +kernel
def t68356 : CertTree := (.branch false t106328 [(2,t106329),(4,t106330),(5,t106331),(7,t106332)])
theorem t68356_ok : checkTreeNode 12 85 10 [1,6,0,9,0,0,4,0,8,3,2] [] [] t68356 = true := by
  dsimp only [t68356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106328_ok,t106329_ok,t106330_ok,t106331_ok,t106332_ok]
  decide +kernel
def t68355 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t68355_ok : checkTreeNode 12 85 10 [1,6,9,0,0,0,4,0,8,3,2] [] [] t68355 = true := by
  decide +kernel
def t68354 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t68354_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,4,0,8,3,2] [9] [] t68354 = true := by
  decide +kernel
def t68353 : CertTree := (.conflictDup 6 8 8 10)
theorem t68353_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,4,8,9,3,2] [] [] t68353 = true := by
  decide +kernel
def t68352 : CertTree := (.branch false t106323 [(2,t106324),(3,t106325),(4,t106326),(8,t106327)])
theorem t68352_ok : checkTreeNode 12 85 10 [1,6,0,0,0,9,4,8,0,3,2] [] [] t68352 = true := by
  dsimp only [t68352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106323_ok,t106324_ok,t106325_ok,t106326_ok,t106327_ok]
  decide +kernel
def t68351 : CertTree := (.branch false t106318 [(2,t106319),(3,t106320),(5,t106321),(8,t106322)])
theorem t68351_ok : checkTreeNode 12 85 10 [1,6,0,0,9,0,4,8,0,3,2] [] [] t68351 = true := by
  dsimp only [t68351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106318_ok,t106319_ok,t106320_ok,t106321_ok,t106322_ok]
  decide +kernel
def t68350 : CertTree := (.branch false t106313 [(2,t106314),(4,t106315),(5,t106316),(8,t106317)])
theorem t68350_ok : checkTreeNode 12 85 10 [1,6,0,9,0,0,4,8,0,3,2] [] [] t68350 = true := by
  dsimp only [t68350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106313_ok,t106314_ok,t106315_ok,t106316_ok,t106317_ok]
  decide +kernel
def t68349 : CertTree := (.branch false t106308 [(3,t106309),(4,t106310),(5,t106311),(8,t106312)])
theorem t68349_ok : checkTreeNode 12 85 10 [1,6,9,0,0,0,4,8,0,3,2] [] [] t68349 = true := by
  dsimp only [t68349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106308_ok,t106309_ok,t106310_ok,t106311_ok,t106312_ok]
  decide +kernel
def t68348 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t68348_ok : checkTreeNode 12 85 10 [1,6,0,0,0,0,4,8,0,3,2] [9] [] t68348 = true := by
  decide +kernel
def t36851 : CertTree := (.branch false t68727 [(3,t68728),(4,t68729),(5,t68730),(6,t68731),(8,t68732)])
theorem t36851_ok : checkTreeNode 12 85 9 [1,6,8,0,0,0,0,4,0,3,2] [] [] t36851 = true := by
  dsimp only [t36851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68727_ok,t68728_ok,t68729_ok,t68730_ok,t68731_ok,t68732_ok]
  decide +kernel
def t36850 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t36850_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,0,4,0,3,2] [8] [] t36850 = true := by
  decide +kernel
def t36694 : CertTree := (.branch false t68354 [(2,t68355),(3,t68356),(4,t68357),(5,t68358),(7,t68359)])
theorem t36694_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,4,0,8,3,2] [] [] t36694 = true := by
  dsimp only [t36694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68354_ok,t68355_ok,t68356_ok,t68357_ok,t68358_ok,t68359_ok]
  decide +kernel
def t36693 : CertTree := (.branch false t68348 [(2,t68349),(3,t68350),(4,t68351),(5,t68352),(8,t68353)])
theorem t36693_ok : checkTreeNode 12 85 9 [1,6,0,0,0,0,4,8,0,3,2] [] [] t36693 = true := by
  dsimp only [t36693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68348_ok,t68349_ok,t68350_ok,t68351_ok,t68352_ok,t68353_ok]
  decide +kernel
end Pure12L85
