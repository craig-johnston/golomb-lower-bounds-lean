import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210917 : CertTree := (.conflictDup 0 3 7 11)
theorem t210917_ok : checkTreeNode 12 85 17 [3,5,16,9,1,13,12,7,11,4,2] [] [] t210917 = true := by
  decide +kernel
def t210916 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210916_ok : checkTreeNode 12 85 17 [3,5,0,9,1,13,12,7,11,4,2] [16] [] t210916 = true := by
  decide +kernel
def t210180 : CertTree := (.branch false t210916 [(2,t210917)])
theorem t210180_ok : checkTreeNode 12 85 16 [3,5,0,9,1,13,12,7,11,4,2] [] [] t210180 = true := by
  dsimp only [t210180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210916_ok,t210917_ok]
  decide +kernel
def t208004 : CertTree := (.conflictDup 4 7 8 11)
theorem t208004_ok : checkTreeNode 12 85 15 [3,5,0,12,1,10,9,7,14,4,2] [] [] t208004 = true := by
  decide +kernel
def t208003 : CertTree := (.conflictDup 2 4 5 8)
theorem t208003_ok : checkTreeNode 12 85 15 [3,5,14,12,1,10,9,7,0,4,2] [] [] t208003 = true := by
  decide +kernel
def t208002 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208002_ok : checkTreeNode 12 85 15 [3,5,0,12,1,10,9,7,0,4,2] [14] [] t208002 = true := by
  decide +kernel
def t208001 : CertTree := (.conflictDup 5 7 7 9)
theorem t208001_ok : checkTreeNode 12 85 15 [3,5,0,10,1,12,9,7,14,4,2] [] [] t208001 = true := by
  decide +kernel
def t208000 : CertTree := (.conflictDup 1 4 4 8)
theorem t208000_ok : checkTreeNode 12 85 15 [3,5,14,10,1,12,9,7,0,4,2] [] [] t208000 = true := by
  decide +kernel
def t207999 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207999_ok : checkTreeNode 12 85 15 [3,5,0,10,1,12,9,7,0,4,2] [14] [] t207999 = true := by
  decide +kernel
def t207998 : CertTree := (.conflictDup 5 7 8 11)
theorem t207998_ok : checkTreeNode 12 85 15 [3,5,0,12,1,9,11,7,14,4,2] [] [] t207998 = true := by
  decide +kernel
def t207997 : CertTree := (.conflictDup 2 5 5 8)
theorem t207997_ok : checkTreeNode 12 85 15 [3,5,14,12,1,9,11,7,0,4,2] [] [] t207997 = true := by
  decide +kernel
def t207996 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207996_ok : checkTreeNode 12 85 15 [3,5,0,12,1,9,11,7,0,4,2] [14] [] t207996 = true := by
  decide +kernel
def t207995 : CertTree := (.conflictDup 4 7 7 10)
theorem t207995_ok : checkTreeNode 12 85 15 [3,5,0,11,1,9,14,7,13,4,2] [] [] t207995 = true := by
  decide +kernel
def t207994 : CertTree := (.conflictDup 1 3 8 11)
theorem t207994_ok : checkTreeNode 12 85 15 [3,5,14,11,1,9,0,7,13,4,2] [] [] t207994 = true := by
  decide +kernel
def t207993 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207993_ok : checkTreeNode 12 85 15 [3,5,0,11,1,9,0,7,13,4,2] [14] [] t207993 = true := by
  decide +kernel
def t207992 : CertTree := (.conflictDup 6 8 8 11)
theorem t207992_ok : checkTreeNode 12 85 15 [3,5,0,11,1,9,13,7,14,4,2] [] [] t207992 = true := by
  decide +kernel
def t207991 : CertTree := (.conflictDup 0 3 5 7)
theorem t207991_ok : checkTreeNode 12 85 15 [3,5,14,11,1,9,13,7,0,4,2] [] [] t207991 = true := by
  decide +kernel
def t207990 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207990_ok : checkTreeNode 12 85 15 [3,5,0,11,1,9,13,7,0,4,2] [14] [] t207990 = true := by
  decide +kernel
def t207989 : CertTree := (.advance 8 10 t210180)
theorem t207989_ok : checkTreeNode 12 85 15 [3,5,0,9,1,13,12,7,11,4,2] [] [] t207989 = true := by
  dsimp only [t207989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210180_ok]
  decide +kernel
def t207988 : CertTree := (.conflictDup 6 8 8 10)
theorem t207988_ok : checkTreeNode 12 85 15 [3,5,0,9,1,12,11,7,14,4,2] [] [] t207988 = true := by
  decide +kernel
def t207987 : CertTree := (.conflictDup 2 4 5 7)
theorem t207987_ok : checkTreeNode 12 85 15 [3,5,14,9,1,12,11,7,0,4,2] [] [] t207987 = true := by
  decide +kernel
def t207986 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207986_ok : checkTreeNode 12 85 15 [3,5,0,9,1,12,11,7,0,4,2] [14] [] t207986 = true := by
  decide +kernel
def t207985 : CertTree := (.conflictDup 4 7 7 11)
theorem t207985_ok : checkTreeNode 12 85 15 [3,5,0,9,1,11,14,7,13,4,2] [] [] t207985 = true := by
  decide +kernel
def t207984 : CertTree := (.conflictDup 1 3 8 11)
theorem t207984_ok : checkTreeNode 12 85 15 [3,5,14,9,1,11,0,7,13,4,2] [] [] t207984 = true := by
  decide +kernel
def t207983 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t207983_ok : checkTreeNode 12 85 15 [3,5,0,9,1,11,0,7,13,4,2] [14] [] t207983 = true := by
  decide +kernel
def t207982 : CertTree := (.conflictDup 6 8 8 11)
theorem t207982_ok : checkTreeNode 12 85 15 [3,5,0,9,1,11,13,7,14,4,2] [] [] t207982 = true := by
  decide +kernel
def t207981 : CertTree := (.conflictDup 0 4 5 8)
theorem t207981_ok : checkTreeNode 12 85 15 [3,5,14,9,1,11,13,7,0,4,2] [] [] t207981 = true := by
  decide +kernel
def t207980 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207980_ok : checkTreeNode 12 85 15 [3,5,0,9,1,11,13,7,0,4,2] [14] [] t207980 = true := by
  decide +kernel
def t207979 : CertTree := (.conflictDup 4 6 8 11)
theorem t207979_ok : checkTreeNode 12 85 15 [3,5,0,11,1,14,7,10,9,4,2] [] [] t207979 = true := by
  decide +kernel
def t207978 : CertTree := (.conflictDup 2 4 7 11)
theorem t207978_ok : checkTreeNode 12 85 15 [3,5,14,11,1,0,7,10,9,4,2] [] [] t207978 = true := by
  decide +kernel
def t207977 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207977_ok : checkTreeNode 12 85 15 [3,5,0,11,1,0,7,10,9,4,2] [14] [] t207977 = true := by
  decide +kernel
def t207976 : CertTree := (.conflictDup 4 6 8 11)
theorem t207976_ok : checkTreeNode 12 85 15 [3,5,0,10,1,14,7,12,9,4,2] [] [] t207976 = true := by
  decide +kernel
def t207975 : CertTree := (.conflictDup 2 5 7 10)
theorem t207975_ok : checkTreeNode 12 85 15 [3,5,14,10,1,0,7,12,9,4,2] [] [] t207975 = true := by
  decide +kernel
def t207974 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207974_ok : checkTreeNode 12 85 15 [3,5,0,10,1,0,7,12,9,4,2] [14] [] t207974 = true := by
  decide +kernel
def t207973 : CertTree := (.conflictDup 1 4 7 10)
theorem t207973_ok : checkTreeNode 12 85 15 [3,5,12,10,1,0,7,14,9,4,2] [] [] t207973 = true := by
  decide +kernel
def t207972 : CertTree := (.conflictDup 4 6 8 11)
theorem t207972_ok : checkTreeNode 12 85 15 [3,5,12,10,1,14,7,0,9,4,2] [] [] t207972 = true := by
  decide +kernel
def t207971 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t207971_ok : checkTreeNode 12 85 15 [3,5,12,10,1,0,7,0,9,4,2] [14] [] t207971 = true := by
  decide +kernel
def t207970 : CertTree := (.conflictDup 4 7 8 10)
theorem t207970_ok : checkTreeNode 12 85 15 [3,5,0,12,1,10,7,9,14,4,2] [] [] t207970 = true := by
  decide +kernel
def t207969 : CertTree := (.conflictDup 2 4 5 8)
theorem t207969_ok : checkTreeNode 12 85 15 [3,5,14,12,1,10,7,9,0,4,2] [] [] t207969 = true := by
  decide +kernel
def t207968 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207968_ok : checkTreeNode 12 85 15 [3,5,0,12,1,10,7,9,0,4,2] [14] [] t207968 = true := by
  decide +kernel
def t207967 : CertTree := (.conflictDup 4 7 8 11)
theorem t207967_ok : checkTreeNode 12 85 15 [3,5,0,10,1,12,7,9,14,4,2] [] [] t207967 = true := by
  decide +kernel
def t207966 : CertTree := (.conflictDup 1 3 5 7)
theorem t207966_ok : checkTreeNode 12 85 15 [3,5,14,10,1,12,7,9,0,4,2] [] [] t207966 = true := by
  decide +kernel
def t207965 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207965_ok : checkTreeNode 12 85 15 [3,5,0,10,1,12,7,9,0,4,2] [14] [] t207965 = true := by
  decide +kernel
def t207964 : CertTree := (.conflictDup 6 8 8 10)
theorem t207964_ok : checkTreeNode 12 85 15 [3,5,0,12,1,9,7,11,14,4,2] [] [] t207964 = true := by
  decide +kernel
def t207963 : CertTree := (.conflictDup 2 5 5 8)
theorem t207963_ok : checkTreeNode 12 85 15 [3,5,14,12,1,9,7,11,0,4,2] [] [] t207963 = true := by
  decide +kernel
def t207962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207962_ok : checkTreeNode 12 85 15 [3,5,0,12,1,9,7,11,0,4,2] [14] [] t207962 = true := by
  decide +kernel
def t207961 : CertTree := (.conflictDup 3 7 7 10)
theorem t207961_ok : checkTreeNode 12 85 15 [3,5,0,9,1,12,7,14,11,4,2] [] [] t207961 = true := by
  decide +kernel
def t207960 : CertTree := (.conflictDup 1 3 5 7)
theorem t207960_ok : checkTreeNode 12 85 15 [3,5,14,9,1,12,7,0,11,4,2] [] [] t207960 = true := by
  decide +kernel
def t207959 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207959_ok : checkTreeNode 12 85 15 [3,5,0,9,1,12,7,0,11,4,2] [14] [] t207959 = true := by
  decide +kernel
def t207958 : CertTree := (.conflictDup 4 7 8 11)
theorem t207958_ok : checkTreeNode 12 85 15 [3,5,0,9,1,12,7,11,14,4,2] [] [] t207958 = true := by
  decide +kernel
def t207957 : CertTree := (.conflictDup 1 3 5 7)
theorem t207957_ok : checkTreeNode 12 85 15 [3,5,14,9,1,12,7,11,0,4,2] [] [] t207957 = true := by
  decide +kernel
def t207956 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207956_ok : checkTreeNode 12 85 15 [3,5,0,9,1,12,7,11,0,4,2] [14] [] t207956 = true := by
  decide +kernel
def t207955 : CertTree := (.conflictDup 6 8 8 11)
theorem t207955_ok : checkTreeNode 12 85 15 [3,5,0,9,1,11,7,13,14,4,2] [] [] t207955 = true := by
  decide +kernel
def t207954 : CertTree := (.conflictDup 0 4 5 8)
theorem t207954_ok : checkTreeNode 12 85 15 [3,5,14,9,1,11,7,13,0,4,2] [] [] t207954 = true := by
  decide +kernel
def t207953 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207953_ok : checkTreeNode 12 85 15 [3,5,0,9,1,11,7,13,0,4,2] [14] [] t207953 = true := by
  decide +kernel
def t207952 : CertTree := (.conflictDup 5 7 7 9)
theorem t207952_ok : checkTreeNode 12 85 15 [3,5,7,0,1,10,13,9,14,4,2] [] [] t207952 = true := by
  decide +kernel
def t207951 : CertTree := (.conflictDup 2 5 6 8)
theorem t207951_ok : checkTreeNode 12 85 15 [3,5,7,14,1,10,13,9,0,4,2] [] [] t207951 = true := by
  decide +kernel
def t207950 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207950_ok : checkTreeNode 12 85 15 [3,5,7,0,1,10,13,9,0,4,2] [14] [] t207950 = true := by
  decide +kernel
def t201357 : CertTree := (.branch false t208002 [(2,t208003),(8,t208004)])
theorem t201357_ok : checkTreeNode 12 85 14 [3,5,0,12,1,10,9,7,0,4,2] [] [] t201357 = true := by
  dsimp only [t201357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208002_ok,t208003_ok,t208004_ok]
  decide +kernel
def t201356 : CertTree := (.branch false t207999 [(2,t208000),(8,t208001)])
theorem t201356_ok : checkTreeNode 12 85 14 [3,5,0,10,1,12,9,7,0,4,2] [] [] t201356 = true := by
  dsimp only [t201356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207999_ok,t208000_ok,t208001_ok]
  decide +kernel
def t201355 : CertTree := (.conflictDup 5 7 7 9)
theorem t201355_ok : checkTreeNode 12 85 14 [3,5,10,0,1,11,9,7,13,4,2] [] [] t201355 = true := by
  decide +kernel
def t201354 : CertTree := (.conflictDup 1 4 4 8)
theorem t201354_ok : checkTreeNode 12 85 14 [3,5,10,13,1,11,9,7,0,4,2] [] [] t201354 = true := by
  decide +kernel
def t201353 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201353_ok : checkTreeNode 12 85 14 [3,5,10,0,1,11,9,7,0,4,2] [13] [] t201353 = true := by
  decide +kernel
def t201352 : CertTree := (.branch false t207996 [(2,t207997),(8,t207998)])
theorem t201352_ok : checkTreeNode 12 85 14 [3,5,0,12,1,9,11,7,0,4,2] [] [] t201352 = true := by
  dsimp only [t201352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207996_ok,t207997_ok,t207998_ok]
  decide +kernel
def t201351 : CertTree := (.branch false t207993 [(2,t207994),(6,t207995)])
theorem t201351_ok : checkTreeNode 12 85 14 [3,5,0,11,1,9,0,7,13,4,2] [] [] t201351 = true := by
  dsimp only [t201351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207993_ok,t207994_ok,t207995_ok]
  decide +kernel
def t201350 : CertTree := (.branch false t207990 [(2,t207991),(8,t207992)])
theorem t201350_ok : checkTreeNode 12 85 14 [3,5,0,11,1,9,13,7,0,4,2] [] [] t201350 = true := by
  dsimp only [t201350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207990_ok,t207991_ok,t207992_ok]
  decide +kernel
def t201349 : CertTree := (.conflictDup 0 3 3 6)
theorem t201349_ok : checkTreeNode 12 85 14 [3,5,13,11,1,9,0,7,0,4,2] [] [] t201349 = true := by
  decide +kernel
def t201348 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201348_ok : checkTreeNode 12 85 14 [3,5,0,11,1,9,0,7,0,4,2] [13] [] t201348 = true := by
  decide +kernel
def t201347 : CertTree := (.advance 4 6 t207989)
theorem t201347_ok : checkTreeNode 12 85 14 [3,5,0,9,1,13,12,7,11,4,2] [] [] t201347 = true := by
  dsimp only [t201347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207989_ok]
  decide +kernel
def t201346 : CertTree := (.conflictDup 2 4 7 10)
theorem t201346_ok : checkTreeNode 12 85 14 [3,5,13,9,1,0,12,7,11,4,2] [] [] t201346 = true := by
  decide +kernel
def t201345 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201345_ok : checkTreeNode 12 85 14 [3,5,0,9,1,0,12,7,11,4,2] [13] [] t201345 = true := by
  decide +kernel
def t201344 : CertTree := (.branch false t207986 [(2,t207987),(8,t207988)])
theorem t201344_ok : checkTreeNode 12 85 14 [3,5,0,9,1,12,11,7,0,4,2] [] [] t201344 = true := by
  dsimp only [t201344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207986_ok,t207987_ok,t207988_ok]
  decide +kernel
def t201343 : CertTree := (.branch false t207983 [(2,t207984),(6,t207985)])
theorem t201343_ok : checkTreeNode 12 85 14 [3,5,0,9,1,11,0,7,13,4,2] [] [] t201343 = true := by
  dsimp only [t201343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207983_ok,t207984_ok,t207985_ok]
  decide +kernel
def t201342 : CertTree := (.branch false t207980 [(2,t207981),(8,t207982)])
theorem t201342_ok : checkTreeNode 12 85 14 [3,5,0,9,1,11,13,7,0,4,2] [] [] t201342 = true := by
  dsimp only [t201342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207980_ok,t207981_ok,t207982_ok]
  decide +kernel
def t201341 : CertTree := (.conflictDup 0 3 3 6)
theorem t201341_ok : checkTreeNode 12 85 14 [3,5,13,9,1,11,0,7,0,4,2] [] [] t201341 = true := by
  decide +kernel
def t201340 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t201340_ok : checkTreeNode 12 85 14 [3,5,0,9,1,11,0,7,0,4,2] [13] [] t201340 = true := by
  decide +kernel
def t201339 : CertTree := (.conflictDup 5 7 7 10)
theorem t201339_ok : checkTreeNode 12 85 14 [3,5,9,0,1,10,13,7,12,4,2] [] [] t201339 = true := by
  decide +kernel
def t201338 : CertTree := (.conflictDup 2 5 7 10)
theorem t201338_ok : checkTreeNode 12 85 14 [3,5,9,13,1,10,0,7,12,4,2] [] [] t201338 = true := by
  decide +kernel
def t201337 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t201337_ok : checkTreeNode 12 85 14 [3,5,9,0,1,10,0,7,12,4,2] [13] [] t201337 = true := by
  decide +kernel
def t201336 : CertTree := (.conflictDup 6 8 8 11)
theorem t201336_ok : checkTreeNode 12 85 14 [3,5,9,0,1,10,12,7,13,4,2] [] [] t201336 = true := by
  decide +kernel
def t201335 : CertTree := (.conflictDup 2 4 5 7)
theorem t201335_ok : checkTreeNode 12 85 14 [3,5,9,13,1,10,12,7,0,4,2] [] [] t201335 = true := by
  decide +kernel
def t201334 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201334_ok : checkTreeNode 12 85 14 [3,5,9,0,1,10,12,7,0,4,2] [13] [] t201334 = true := by
  decide +kernel
def t201333 : CertTree := (.branch false t207977 [(2,t207978),(5,t207979)])
theorem t201333_ok : checkTreeNode 12 85 14 [3,5,0,11,1,0,7,10,9,4,2] [] [] t201333 = true := by
  dsimp only [t201333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207977_ok,t207978_ok,t207979_ok]
  decide +kernel
def t201332 : CertTree := (.branch false t207974 [(2,t207975),(5,t207976)])
theorem t201332_ok : checkTreeNode 12 85 14 [3,5,0,10,1,0,7,12,9,4,2] [] [] t201332 = true := by
  dsimp only [t201332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207974_ok,t207975_ok,t207976_ok]
  decide +kernel
def t201331 : CertTree := (.branch false t207971 [(5,t207972),(7,t207973)])
theorem t201331_ok : checkTreeNode 12 85 14 [3,5,12,10,1,0,7,0,9,4,2] [] [] t201331 = true := by
  dsimp only [t201331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207971_ok,t207972_ok,t207973_ok]
  decide +kernel
def t201330 : CertTree := (.branch false t207968 [(2,t207969),(8,t207970)])
theorem t201330_ok : checkTreeNode 12 85 14 [3,5,0,12,1,10,7,9,0,4,2] [] [] t201330 = true := by
  dsimp only [t201330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207968_ok,t207969_ok,t207970_ok]
  decide +kernel
def t201329 : CertTree := (.branch false t207965 [(2,t207966),(8,t207967)])
theorem t201329_ok : checkTreeNode 12 85 14 [3,5,0,10,1,12,7,9,0,4,2] [] [] t201329 = true := by
  dsimp only [t201329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207965_ok,t207966_ok,t207967_ok]
  decide +kernel
def t201328 : CertTree := (.branch false t207962 [(2,t207963),(8,t207964)])
theorem t201328_ok : checkTreeNode 12 85 14 [3,5,0,12,1,9,7,11,0,4,2] [] [] t201328 = true := by
  dsimp only [t201328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207962_ok,t207963_ok,t207964_ok]
  decide +kernel
def t201327 : CertTree := (.conflictDup 3 6 7 9)
theorem t201327_ok : checkTreeNode 12 85 14 [3,5,0,9,1,13,7,12,11,4,2] [] [] t201327 = true := by
  decide +kernel
def t201326 : CertTree := (.conflictDup 1 4 7 10)
theorem t201326_ok : checkTreeNode 12 85 14 [3,5,13,9,1,0,7,12,11,4,2] [] [] t201326 = true := by
  decide +kernel
def t201325 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t201325_ok : checkTreeNode 12 85 14 [3,5,0,9,1,0,7,12,11,4,2] [13] [] t201325 = true := by
  decide +kernel
def t201324 : CertTree := (.branch false t207959 [(2,t207960),(7,t207961)])
theorem t201324_ok : checkTreeNode 12 85 14 [3,5,0,9,1,12,7,0,11,4,2] [] [] t201324 = true := by
  dsimp only [t201324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207959_ok,t207960_ok,t207961_ok]
  decide +kernel
def t201323 : CertTree := (.branch false t207956 [(2,t207957),(8,t207958)])
theorem t201323_ok : checkTreeNode 12 85 14 [3,5,0,9,1,12,7,11,0,4,2] [] [] t201323 = true := by
  dsimp only [t201323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207956_ok,t207957_ok,t207958_ok]
  decide +kernel
def t201322 : CertTree := (.conflictDup 4 7 8 11)
theorem t201322_ok : checkTreeNode 12 85 14 [3,5,0,9,1,11,7,0,13,4,2] [] [] t201322 = true := by
  decide +kernel
def t201321 : CertTree := (.branch false t207953 [(2,t207954),(8,t207955)])
theorem t201321_ok : checkTreeNode 12 85 14 [3,5,0,9,1,11,7,13,0,4,2] [] [] t201321 = true := by
  dsimp only [t201321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207953_ok,t207954_ok,t207955_ok]
  decide +kernel
def t201320 : CertTree := (.conflictDup 1 3 5 7)
theorem t201320_ok : checkTreeNode 12 85 14 [3,5,13,9,1,11,7,0,0,4,2] [] [] t201320 = true := by
  decide +kernel
def t201319 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t201319_ok : checkTreeNode 12 85 14 [3,5,0,9,1,11,7,0,0,4,2] [13] [] t201319 = true := by
  decide +kernel
def t201318 : CertTree := (.dual 2 [(1,p 0x739c2908)] [])
theorem t201318_ok : checkTreeNode 12 85 14 [3,5,7,0,1,10,0,9,13,4,2] [] [] t201318 = true := by
  decide +kernel
def t201317 : CertTree := (.branch false t207950 [(3,t207951),(8,t207952)])
theorem t201317_ok : checkTreeNode 12 85 14 [3,5,7,0,1,10,13,9,0,4,2] [] [] t201317 = true := by
  dsimp only [t201317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207950_ok,t207951_ok,t207952_ok]
  decide +kernel
def t201316 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201316_ok : checkTreeNode 12 85 14 [3,5,7,13,1,10,0,9,0,4,2] [] [] t201316 = true := by
  decide +kernel
def t201315 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201315_ok : checkTreeNode 12 85 14 [3,5,7,0,1,10,0,9,0,4,2] [13] [] t201315 = true := by
  decide +kernel
def t186005 : CertTree := (.conflictDup 6 8 8 10)
theorem t186005_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,9,7,12,4,2] [] [] t186005 = true := by
  decide +kernel
def t186004 : CertTree := (.advance 3 5 t201357)
theorem t186004_ok : checkTreeNode 12 85 13 [3,5,0,12,1,10,9,7,0,4,2] [] [] t186004 = true := by
  dsimp only [t186004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201357_ok]
  decide +kernel
def t186003 : CertTree := (.conflictDup 0 3 4 7)
theorem t186003_ok : checkTreeNode 12 85 13 [3,5,12,0,1,10,9,7,0,4,2] [] [] t186003 = true := by
  decide +kernel
def t186002 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186002_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,9,7,0,4,2] [12] [] t186002 = true := by
  decide +kernel
def t186001 : CertTree := (.conflictDup 6 8 8 10)
theorem t186001_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,9,7,12,4,2] [] [] t186001 = true := by
  decide +kernel
def t186000 : CertTree := (.advance 4 6 t201356)
theorem t186000_ok : checkTreeNode 12 85 13 [3,5,0,10,1,12,9,7,0,4,2] [] [] t186000 = true := by
  dsimp only [t186000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201356_ok]
  decide +kernel
def t185999 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t185999_ok : checkTreeNode 12 85 13 [3,5,12,10,1,0,9,7,0,4,2] [] [] t185999 = true := by
  decide +kernel
def t185998 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185998_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,9,7,0,4,2] [12] [] t185998 = true := by
  decide +kernel
def t185997 : CertTree := (.branch false t201353 [(3,t201354),(8,t201355)])
theorem t185997_ok : checkTreeNode 12 85 13 [3,5,10,0,1,11,9,7,0,4,2] [] [] t185997 = true := by
  dsimp only [t185997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201353_ok,t201354_ok,t201355_ok]
  decide +kernel
def t185996 : CertTree := (.conflictDup 4 7 7 10)
theorem t185996_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,12,7,11,4,2] [] [] t185996 = true := by
  decide +kernel
def t185995 : CertTree := (.conflictDup 3 6 7 10)
theorem t185995_ok : checkTreeNode 12 85 13 [3,5,0,12,1,9,0,7,11,4,2] [] [] t185995 = true := by
  decide +kernel
def t185994 : CertTree := (.conflictDup 1 3 8 11)
theorem t185994_ok : checkTreeNode 12 85 13 [3,5,12,0,1,9,0,7,11,4,2] [] [] t185994 = true := by
  decide +kernel
def t185993 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t185993_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,0,7,11,4,2] [12] [] t185993 = true := by
  decide +kernel
def t185992 : CertTree := (.conflictDup 6 8 8 11)
theorem t185992_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,11,7,12,4,2] [] [] t185992 = true := by
  decide +kernel
def t185991 : CertTree := (.advance 3 5 t201352)
theorem t185991_ok : checkTreeNode 12 85 13 [3,5,0,12,1,9,11,7,0,4,2] [] [] t185991 = true := by
  dsimp only [t185991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201352_ok]
  decide +kernel
def t185990 : CertTree := (.conflictDup 0 3 5 7)
theorem t185990_ok : checkTreeNode 12 85 13 [3,5,12,0,1,9,11,7,0,4,2] [] [] t185990 = true := by
  decide +kernel
def t185989 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185989_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,11,7,0,4,2] [12] [] t185989 = true := by
  decide +kernel
def t185988 : CertTree := (.branch false t201348 [(2,t201349),(6,t201350),(8,t201351)])
theorem t185988_ok : checkTreeNode 12 85 13 [3,5,0,11,1,9,0,7,0,4,2] [] [] t185988 = true := by
  dsimp only [t185988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201348_ok,t201349_ok,t201350_ok,t201351_ok]
  decide +kernel
def t185987 : CertTree := (.conflictDup 1 3 8 10)
theorem t185987_ok : checkTreeNode 12 85 13 [3,5,11,0,1,9,0,7,12,4,2] [] [] t185987 = true := by
  decide +kernel
def t185986 : CertTree := (.conflictDup 0 3 6 8)
theorem t185986_ok : checkTreeNode 12 85 13 [3,5,11,0,1,9,12,7,0,4,2] [] [] t185986 = true := by
  decide +kernel
def t185985 : CertTree := (.dual 6 [(1,p 0x2e5a5044839841ca)] [])
theorem t185985_ok : checkTreeNode 12 85 13 [3,5,11,12,1,9,0,7,0,4,2] [] [] t185985 = true := by
  decide +kernel
def t185984 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185984_ok : checkTreeNode 12 85 13 [3,5,11,0,1,9,0,7,0,4,2] [12] [] t185984 = true := by
  decide +kernel
def t185983 : CertTree := (.branch false t201345 [(2,t201346),(5,t201347)])
theorem t185983_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,12,7,11,4,2] [] [] t185983 = true := by
  dsimp only [t185983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201345_ok,t201346_ok,t201347_ok]
  decide +kernel
def t185982 : CertTree := (.conflictDup 3 6 7 10)
theorem t185982_ok : checkTreeNode 12 85 13 [3,5,0,9,1,12,0,7,11,4,2] [] [] t185982 = true := by
  decide +kernel
def t185981 : CertTree := (.conflictDup 1 3 8 11)
theorem t185981_ok : checkTreeNode 12 85 13 [3,5,12,9,1,0,0,7,11,4,2] [] [] t185981 = true := by
  decide +kernel
def t185980 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t185980_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,0,7,11,4,2] [12] [] t185980 = true := by
  decide +kernel
def t185979 : CertTree := (.conflictDup 6 8 8 11)
theorem t185979_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,11,7,12,4,2] [] [] t185979 = true := by
  decide +kernel
def t185978 : CertTree := (.advance 4 6 t201344)
theorem t185978_ok : checkTreeNode 12 85 13 [3,5,0,9,1,12,11,7,0,4,2] [] [] t185978 = true := by
  dsimp only [t185978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201344_ok]
  decide +kernel
def t185977 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t185977_ok : checkTreeNode 12 85 13 [3,5,12,9,1,0,11,7,0,4,2] [] [] t185977 = true := by
  decide +kernel
def t185976 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185976_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,11,7,0,4,2] [12] [] t185976 = true := by
  decide +kernel
def t185975 : CertTree := (.branch false t201340 [(2,t201341),(6,t201342),(8,t201343)])
theorem t185975_ok : checkTreeNode 12 85 13 [3,5,0,9,1,11,0,7,0,4,2] [] [] t185975 = true := by
  dsimp only [t185975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201340_ok,t201341_ok,t201342_ok,t201343_ok]
  decide +kernel
def t185974 : CertTree := (.branch false t201337 [(3,t201338),(6,t201339)])
theorem t185974_ok : checkTreeNode 12 85 13 [3,5,9,0,1,10,0,7,12,4,2] [] [] t185974 = true := by
  dsimp only [t185974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201337_ok,t201338_ok,t201339_ok]
  decide +kernel
def t185973 : CertTree := (.branch false t201334 [(3,t201335),(8,t201336)])
theorem t185973_ok : checkTreeNode 12 85 13 [3,5,9,0,1,10,12,7,0,4,2] [] [] t185973 = true := by
  dsimp only [t185973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201334_ok,t201335_ok,t201336_ok]
  decide +kernel
def t185972 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t185972_ok : checkTreeNode 12 85 13 [3,5,9,12,1,10,0,7,0,4,2] [] [] t185972 = true := by
  decide +kernel
def t185971 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185971_ok : checkTreeNode 12 85 13 [3,5,9,0,1,10,0,7,0,4,2] [12] [] t185971 = true := by
  decide +kernel
def t185970 : CertTree := (.advance 8 10 t201333)
theorem t185970_ok : checkTreeNode 12 85 13 [3,5,0,11,1,0,7,10,9,4,2] [] [] t185970 = true := by
  dsimp only [t185970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201333_ok]
  decide +kernel
def t185969 : CertTree := (.advance 8 10 t201332)
theorem t185969_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,7,12,9,4,2] [] [] t185969 = true := by
  dsimp only [t185969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201332_ok]
  decide +kernel
def t185968 : CertTree := (.conflictDup 4 6 8 10)
theorem t185968_ok : checkTreeNode 12 85 13 [3,5,0,10,1,12,7,0,9,4,2] [] [] t185968 = true := by
  decide +kernel
def t185967 : CertTree := (.advance 8 10 t201331)
theorem t185967_ok : checkTreeNode 12 85 13 [3,5,12,10,1,0,7,0,9,4,2] [] [] t185967 = true := by
  dsimp only [t185967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201331_ok]
  decide +kernel
def t185966 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185966_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,7,0,9,4,2] [12] [] t185966 = true := by
  decide +kernel
def t185965 : CertTree := (.conflictDup 4 7 8 11)
theorem t185965_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,7,9,12,4,2] [] [] t185965 = true := by
  decide +kernel
def t185964 : CertTree := (.advance 3 5 t201330)
theorem t185964_ok : checkTreeNode 12 85 13 [3,5,0,12,1,10,7,9,0,4,2] [] [] t185964 = true := by
  dsimp only [t185964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201330_ok]
  decide +kernel
def t185963 : CertTree := (.conflictDup 1 3 5 7)
theorem t185963_ok : checkTreeNode 12 85 13 [3,5,12,0,1,10,7,9,0,4,2] [] [] t185963 = true := by
  decide +kernel
def t185962 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185962_ok : checkTreeNode 12 85 13 [3,5,0,0,1,10,7,9,0,4,2] [12] [] t185962 = true := by
  decide +kernel
def t185961 : CertTree := (.conflictDup 6 8 8 10)
theorem t185961_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,7,9,12,4,2] [] [] t185961 = true := by
  decide +kernel
def t185960 : CertTree := (.advance 4 6 t201329)
theorem t185960_ok : checkTreeNode 12 85 13 [3,5,0,10,1,12,7,9,0,4,2] [] [] t185960 = true := by
  dsimp only [t185960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201329_ok]
  decide +kernel
def t185959 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t185959_ok : checkTreeNode 12 85 13 [3,5,12,10,1,0,7,9,0,4,2] [] [] t185959 = true := by
  decide +kernel
def t185958 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185958_ok : checkTreeNode 12 85 13 [3,5,0,10,1,0,7,9,0,4,2] [12] [] t185958 = true := by
  decide +kernel
def t185957 : CertTree := (.conflictDup 6 8 8 11)
theorem t185957_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,7,11,12,4,2] [] [] t185957 = true := by
  decide +kernel
def t185956 : CertTree := (.advance 3 5 t201328)
theorem t185956_ok : checkTreeNode 12 85 13 [3,5,0,12,1,9,7,11,0,4,2] [] [] t185956 = true := by
  dsimp only [t185956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201328_ok]
  decide +kernel
def t185955 : CertTree := (.conflictDup 1 3 4 7)
theorem t185955_ok : checkTreeNode 12 85 13 [3,5,12,0,1,9,7,11,0,4,2] [] [] t185955 = true := by
  decide +kernel
def t185954 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t185954_ok : checkTreeNode 12 85 13 [3,5,0,0,1,9,7,11,0,4,2] [12] [] t185954 = true := by
  decide +kernel
def t185953 : CertTree := (.branch false t201325 [(2,t201326),(5,t201327)])
theorem t185953_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,7,12,11,4,2] [] [] t185953 = true := by
  dsimp only [t185953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201325_ok,t201326_ok,t201327_ok]
  decide +kernel
def t185952 : CertTree := (.advance 4 6 t201324)
theorem t185952_ok : checkTreeNode 12 85 13 [3,5,0,9,1,12,7,0,11,4,2] [] [] t185952 = true := by
  dsimp only [t185952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201324_ok]
  decide +kernel
def t185951 : CertTree := (.conflictDup 1 3 8 11)
theorem t185951_ok : checkTreeNode 12 85 13 [3,5,12,9,1,0,7,0,11,4,2] [] [] t185951 = true := by
  decide +kernel
def t185950 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185950_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,7,0,11,4,2] [12] [] t185950 = true := by
  decide +kernel
def t185949 : CertTree := (.conflictDup 6 8 8 11)
theorem t185949_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,7,11,12,4,2] [] [] t185949 = true := by
  decide +kernel
def t185948 : CertTree := (.advance 4 6 t201323)
theorem t185948_ok : checkTreeNode 12 85 13 [3,5,0,9,1,12,7,11,0,4,2] [] [] t185948 = true := by
  dsimp only [t185948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201323_ok]
  decide +kernel
def t185947 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t185947_ok : checkTreeNode 12 85 13 [3,5,12,9,1,0,7,11,0,4,2] [] [] t185947 = true := by
  decide +kernel
def t185946 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185946_ok : checkTreeNode 12 85 13 [3,5,0,9,1,0,7,11,0,4,2] [12] [] t185946 = true := by
  decide +kernel
def t185945 : CertTree := (.branch false t201319 [(2,t201320),(7,t201321),(8,t201322)])
theorem t185945_ok : checkTreeNode 12 85 13 [3,5,0,9,1,11,7,0,0,4,2] [] [] t185945 = true := by
  dsimp only [t185945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201319_ok,t201320_ok,t201321_ok,t201322_ok]
  decide +kernel
def t185944 : CertTree := (.branch false t201315 [(3,t201316),(6,t201317),(8,t201318)])
theorem t185944_ok : checkTreeNode 12 85 13 [3,5,7,0,1,10,0,9,0,4,2] [] [] t185944 = true := by
  dsimp only [t185944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201315_ok,t201316_ok,t201317_ok,t201318_ok]
  decide +kernel
def t157130 : CertTree := (.branch false t186002 [(2,t186003),(3,t186004),(8,t186005)])
theorem t157130_ok : checkTreeNode 12 85 12 [3,5,0,0,1,10,9,7,0,4,2] [] [] t157130 = true := by
  dsimp only [t157130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186002_ok,t186003_ok,t186004_ok,t186005_ok]
  decide +kernel
def t157129 : CertTree := (.branch false t185998 [(2,t185999),(5,t186000),(8,t186001)])
theorem t157129_ok : checkTreeNode 12 85 12 [3,5,0,10,1,0,9,7,0,4,2] [] [] t157129 = true := by
  dsimp only [t157129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185998_ok,t185999_ok,t186000_ok,t186001_ok]
  decide +kernel
def t157128 : CertTree := (.conflictDup 1 3 8 10)
theorem t157128_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,9,7,11,4,2] [] [] t157128 = true := by
  decide +kernel
def t157127 : CertTree := (.advance 4 6 t185997)
theorem t157127_ok : checkTreeNode 12 85 12 [3,5,10,0,1,11,9,7,0,4,2] [] [] t157127 = true := by
  dsimp only [t157127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185997_ok]
  decide +kernel
def t157126 : CertTree := (.dual 10003 [(455,p 0x5cb4a0524e4483143188),(909,p 0x5cb4a04a4e4483143188),(454,p 0x318c)] [])
theorem t157126_ok : checkTreeNode 12 85 12 [3,5,10,11,1,0,9,7,0,4,2] [] [] t157126 = true := by
  decide +kernel
def t157125 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157125_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,9,7,0,4,2] [11] [] t157125 = true := by
  decide +kernel
def t157124 : CertTree := (.branch false t185993 [(2,t185994),(3,t185995),(6,t185996)])
theorem t157124_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,0,7,11,4,2] [] [] t157124 = true := by
  dsimp only [t157124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185993_ok,t185994_ok,t185995_ok,t185996_ok]
  decide +kernel
def t157123 : CertTree := (.branch false t185989 [(2,t185990),(3,t185991),(8,t185992)])
theorem t157123_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,11,7,0,4,2] [] [] t157123 = true := by
  dsimp only [t157123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185989_ok,t185990_ok,t185991_ok,t185992_ok]
  decide +kernel
def t157122 : CertTree := (.advance 3 5 t185988)
theorem t157122_ok : checkTreeNode 12 85 12 [3,5,0,11,1,9,0,7,0,4,2] [] [] t157122 = true := by
  dsimp only [t157122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185988_ok]
  decide +kernel
def t157121 : CertTree := (.branch false t185984 [(3,t185985),(6,t185986),(8,t185987)])
theorem t157121_ok : checkTreeNode 12 85 12 [3,5,11,0,1,9,0,7,0,4,2] [] [] t157121 = true := by
  dsimp only [t157121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185984_ok,t185985_ok,t185986_ok,t185987_ok]
  decide +kernel
def t157120 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157120_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,0,7,0,4,2] [11] [] t157120 = true := by
  decide +kernel
def t157119 : CertTree := (.branch false t185980 [(2,t185981),(5,t185982),(6,t185983)])
theorem t157119_ok : checkTreeNode 12 85 12 [3,5,0,9,1,0,0,7,11,4,2] [] [] t157119 = true := by
  dsimp only [t157119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185980_ok,t185981_ok,t185982_ok,t185983_ok]
  decide +kernel
def t157118 : CertTree := (.branch false t185976 [(2,t185977),(5,t185978),(8,t185979)])
theorem t157118_ok : checkTreeNode 12 85 12 [3,5,0,9,1,0,11,7,0,4,2] [] [] t157118 = true := by
  dsimp only [t157118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185976_ok,t185977_ok,t185978_ok,t185979_ok]
  decide +kernel
def t157117 : CertTree := (.advance 4 6 t185975)
theorem t157117_ok : checkTreeNode 12 85 12 [3,5,0,9,1,11,0,7,0,4,2] [] [] t157117 = true := by
  dsimp only [t157117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185975_ok]
  decide +kernel
def t157116 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t157116_ok : checkTreeNode 12 85 12 [3,5,11,9,1,0,0,7,0,4,2] [] [] t157116 = true := by
  decide +kernel
def t157115 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t157115_ok : checkTreeNode 12 85 12 [3,5,0,9,1,0,0,7,0,4,2] [11] [] t157115 = true := by
  decide +kernel
def t157114 : CertTree := (.branch false t185971 [(3,t185972),(6,t185973),(8,t185974)])
theorem t157114_ok : checkTreeNode 12 85 12 [3,5,9,0,1,10,0,7,0,4,2] [] [] t157114 = true := by
  dsimp only [t157114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185971_ok,t185972_ok,t185973_ok,t185974_ok]
  decide +kernel
def t157113 : CertTree := (.conflictDup 4 7 7 9)
theorem t157113_ok : checkTreeNode 12 85 12 [3,5,0,0,1,11,7,10,9,4,2] [] [] t157113 = true := by
  decide +kernel
def t157112 : CertTree := (.advance 3 5 t185970)
theorem t157112_ok : checkTreeNode 12 85 12 [3,5,0,11,1,0,7,10,9,4,2] [] [] t157112 = true := by
  dsimp only [t157112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185970_ok]
  decide +kernel
def t157111 : CertTree := (.conflictDup 0 3 7 9)
theorem t157111_ok : checkTreeNode 12 85 12 [3,5,11,0,1,0,7,10,9,4,2] [] [] t157111 = true := by
  decide +kernel
def t157110 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t157110_ok : checkTreeNode 12 85 12 [3,5,0,0,1,0,7,10,9,4,2] [11] [] t157110 = true := by
  decide +kernel
def t157109 : CertTree := (.branch false t185966 [(2,t185967),(5,t185968),(7,t185969)])
theorem t157109_ok : checkTreeNode 12 85 12 [3,5,0,10,1,0,7,0,9,4,2] [] [] t157109 = true := by
  dsimp only [t157109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185966_ok,t185967_ok,t185968_ok,t185969_ok]
  decide +kernel
def t157108 : CertTree := (.branch false t185962 [(2,t185963),(3,t185964),(8,t185965)])
theorem t157108_ok : checkTreeNode 12 85 12 [3,5,0,0,1,10,7,9,0,4,2] [] [] t157108 = true := by
  dsimp only [t157108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185962_ok,t185963_ok,t185964_ok,t185965_ok]
  decide +kernel
def t157107 : CertTree := (.branch false t185958 [(2,t185959),(5,t185960),(8,t185961)])
theorem t157107_ok : checkTreeNode 12 85 12 [3,5,0,10,1,0,7,9,0,4,2] [] [] t157107 = true := by
  dsimp only [t157107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185958_ok,t185959_ok,t185960_ok,t185961_ok]
  decide +kernel
def t157106 : CertTree := (.conflictDup 1 3 8 10)
theorem t157106_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,7,9,11,4,2] [] [] t157106 = true := by
  decide +kernel
def t157105 : CertTree := (.conflictDup 0 3 5 7)
theorem t157105_ok : checkTreeNode 12 85 12 [3,5,10,0,1,11,7,9,0,4,2] [] [] t157105 = true := by
  decide +kernel
def t157104 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t157104_ok : checkTreeNode 12 85 12 [3,5,10,11,1,0,7,9,0,4,2] [] [] t157104 = true := by
  decide +kernel
def t157103 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157103_ok : checkTreeNode 12 85 12 [3,5,10,0,1,0,7,9,0,4,2] [11] [] t157103 = true := by
  decide +kernel
def t157102 : CertTree := (.conflictDup 4 7 8 11)
theorem t157102_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,7,0,11,4,2] [] [] t157102 = true := by
  decide +kernel
def t157101 : CertTree := (.branch false t185954 [(2,t185955),(3,t185956),(8,t185957)])
theorem t157101_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,7,11,0,4,2] [] [] t157101 = true := by
  dsimp only [t157101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185954_ok,t185955_ok,t185956_ok,t185957_ok]
  decide +kernel
def t157100 : CertTree := (.dual 10000 [(3333,p 0xba2420e1c318818c2),(3334,p 0x4210)] [])
theorem t157100_ok : checkTreeNode 12 85 12 [3,5,0,11,1,9,7,0,0,4,2] [] [] t157100 = true := by
  decide +kernel
def t157099 : CertTree := (.conflictDup 1 3 5 7)
theorem t157099_ok : checkTreeNode 12 85 12 [3,5,11,0,1,9,7,0,0,4,2] [] [] t157099 = true := by
  decide +kernel
def t157098 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t157098_ok : checkTreeNode 12 85 12 [3,5,0,0,1,9,7,0,0,4,2] [11] [] t157098 = true := by
  decide +kernel
def t157097 : CertTree := (.branch false t185950 [(2,t185951),(5,t185952),(7,t185953)])
theorem t157097_ok : checkTreeNode 12 85 12 [3,5,0,9,1,0,7,0,11,4,2] [] [] t157097 = true := by
  dsimp only [t157097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185950_ok,t185951_ok,t185952_ok,t185953_ok]
  decide +kernel
def t157096 : CertTree := (.branch false t185946 [(2,t185947),(5,t185948),(8,t185949)])
theorem t157096_ok : checkTreeNode 12 85 12 [3,5,0,9,1,0,7,11,0,4,2] [] [] t157096 = true := by
  dsimp only [t157096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185946_ok,t185947_ok,t185948_ok,t185949_ok]
  decide +kernel
def t157095 : CertTree := (.advance 4 6 t185945)
theorem t157095_ok : checkTreeNode 12 85 12 [3,5,0,9,1,11,7,0,0,4,2] [] [] t157095 = true := by
  dsimp only [t157095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185945_ok]
  decide +kernel
def t157094 : CertTree := (.dual 20 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143188),(1,p 0xbaa420e3c73143188)] [])
theorem t157094_ok : checkTreeNode 12 85 12 [3,5,11,9,1,0,7,0,0,4,2] [] [] t157094 = true := by
  decide +kernel
def t157093 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t157093_ok : checkTreeNode 12 85 12 [3,5,0,9,1,0,7,0,0,4,2] [11] [] t157093 = true := by
  decide +kernel
def t157092 : CertTree := (.conflictDup 0 3 8 10)
theorem t157092_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,10,9,11,4,2] [] [] t157092 = true := by
  decide +kernel
def t157091 : CertTree := (.conflictDup 1 3 4 6)
theorem t157091_ok : checkTreeNode 12 85 12 [3,5,7,0,1,11,10,9,0,4,2] [] [] t157091 = true := by
  decide +kernel
def t157090 : CertTree := (.conflictDup 2 5 6 8)
theorem t157090_ok : checkTreeNode 12 85 12 [3,5,7,11,1,0,10,9,0,4,2] [] [] t157090 = true := by
  decide +kernel
def t157089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157089_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,10,9,0,4,2] [11] [] t157089 = true := by
  decide +kernel
def t157088 : CertTree := (.advance 1 3 t185944)
theorem t157088_ok : checkTreeNode 12 85 12 [3,5,7,0,1,10,0,9,0,4,2] [] [] t157088 = true := by
  dsimp only [t157088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185944_ok]
  decide +kernel
def t157087 : CertTree := (.conflictDup 0 3 8 10)
theorem t157087_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,9,10,11,4,2] [] [] t157087 = true := by
  decide +kernel
def t157086 : CertTree := (.conflictDup 1 3 4 6)
theorem t157086_ok : checkTreeNode 12 85 12 [3,5,7,0,1,11,9,10,0,4,2] [] [] t157086 = true := by
  decide +kernel
def t157085 : CertTree := (.conflictDup 2 5 6 8)
theorem t157085_ok : checkTreeNode 12 85 12 [3,5,7,11,1,0,9,10,0,4,2] [] [] t157085 = true := by
  decide +kernel
def t157084 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157084_ok : checkTreeNode 12 85 12 [3,5,7,0,1,0,9,10,0,4,2] [11] [] t157084 = true := by
  decide +kernel
def t117185 : CertTree := (.conflictDup 6 8 8 11)
theorem t117185_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,9,7,10,4,2] [] [] t117185 = true := by
  decide +kernel
def t117184 : CertTree := (.advance 4 6 t157130)
theorem t117184_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,9,7,0,4,2] [] [] t117184 = true := by
  dsimp only [t117184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157130_ok]
  decide +kernel
def t117183 : CertTree := (.advance 3 5 t157129)
theorem t117183_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,9,7,0,4,2] [] [] t117183 = true := by
  dsimp only [t117183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157129_ok]
  decide +kernel
def t117182 : CertTree := (.branch false t157125 [(3,t157126),(5,t157127),(8,t157128)])
theorem t117182_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,9,7,0,4,2] [] [] t117182 = true := by
  dsimp only [t117182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157125_ok,t157126_ok,t157127_ok,t157128_ok]
  decide +kernel
def t117181 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117181_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,9,7,0,4,2] [10] [] t117181 = true := by
  decide +kernel
def t117180 : CertTree := (.branch false t157120 [(2,t157121),(3,t157122),(6,t157123),(8,t157124)])
theorem t117180_ok : checkTreeNode 12 85 11 [3,5,0,0,1,9,0,7,0,4,2] [] [] t117180 = true := by
  dsimp only [t117180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157120_ok,t157121_ok,t157122_ok,t157123_ok,t157124_ok]
  decide +kernel
def t117179 : CertTree := (.branch false t157115 [(2,t157116),(5,t157117),(6,t157118),(8,t157119)])
theorem t117179_ok : checkTreeNode 12 85 11 [3,5,0,9,1,0,0,7,0,4,2] [] [] t117179 = true := by
  dsimp only [t117179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157115_ok,t157116_ok,t157117_ok,t157118_ok,t157119_ok]
  decide +kernel
def t117178 : CertTree := (.conflictDup 1 3 8 10)
theorem t117178_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,0,7,10,4,2] [] [] t117178 = true := by
  decide +kernel
def t117177 : CertTree := (.conflictDup 0 3 6 8)
theorem t117177_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,10,7,0,4,2] [] [] t117177 = true := by
  decide +kernel
def t117176 : CertTree := (.advance 4 6 t157114)
theorem t117176_ok : checkTreeNode 12 85 11 [3,5,9,0,1,10,0,7,0,4,2] [] [] t117176 = true := by
  dsimp only [t117176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157114_ok]
  decide +kernel
def t117175 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t117175_ok : checkTreeNode 12 85 11 [3,5,9,10,1,0,0,7,0,4,2] [] [] t117175 = true := by
  decide +kernel
def t117174 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117174_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,0,7,0,4,2] [10] [] t117174 = true := by
  decide +kernel
def t117173 : CertTree := (.branch false t157110 [(2,t157111),(3,t157112),(5,t157113)])
theorem t117173_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,10,9,4,2] [] [] t117173 = true := by
  dsimp only [t117173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157110_ok,t157111_ok,t157112_ok,t157113_ok]
  decide +kernel
def t117172 : CertTree := (.dual 4 [(1,p 0x890838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t117172_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,7,0,9,4,2] [] [] t117172 = true := by
  decide +kernel
def t117171 : CertTree := (.advance 3 5 t157109)
theorem t117171_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,7,0,9,4,2] [] [] t117171 = true := by
  dsimp only [t117171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157109_ok]
  decide +kernel
def t117170 : CertTree := (.conflictDup 1 3 8 11)
theorem t117170_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,7,0,9,4,2] [] [] t117170 = true := by
  decide +kernel
def t117169 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117169_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,0,9,4,2] [10] [] t117169 = true := by
  decide +kernel
def t117168 : CertTree := (.conflictDup 6 8 8 11)
theorem t117168_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,9,10,4,2] [] [] t117168 = true := by
  decide +kernel
def t117167 : CertTree := (.advance 4 6 t157108)
theorem t117167_ok : checkTreeNode 12 85 11 [3,5,0,0,1,10,7,9,0,4,2] [] [] t117167 = true := by
  dsimp only [t117167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157108_ok]
  decide +kernel
def t117166 : CertTree := (.advance 3 5 t157107)
theorem t117166_ok : checkTreeNode 12 85 11 [3,5,0,10,1,0,7,9,0,4,2] [] [] t117166 = true := by
  dsimp only [t117166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157107_ok]
  decide +kernel
def t117165 : CertTree := (.branch false t157103 [(3,t157104),(5,t157105),(8,t157106)])
theorem t117165_ok : checkTreeNode 12 85 11 [3,5,10,0,1,0,7,9,0,4,2] [] [] t117165 = true := by
  dsimp only [t117165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157103_ok,t157104_ok,t157105_ok,t157106_ok]
  decide +kernel
def t117164 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117164_ok : checkTreeNode 12 85 11 [3,5,0,0,1,0,7,9,0,4,2] [10] [] t117164 = true := by
  decide +kernel
def t117163 : CertTree := (.branch false t157098 [(2,t157099),(3,t157100),(7,t157101),(8,t157102)])
theorem t117163_ok : checkTreeNode 12 85 11 [3,5,0,0,1,9,7,0,0,4,2] [] [] t117163 = true := by
  dsimp only [t117163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157098_ok,t157099_ok,t157100_ok,t157101_ok,t157102_ok]
  decide +kernel
def t117162 : CertTree := (.branch false t157093 [(2,t157094),(5,t157095),(7,t157096),(8,t157097)])
theorem t117162_ok : checkTreeNode 12 85 11 [3,5,0,9,1,0,7,0,0,4,2] [] [] t117162 = true := by
  dsimp only [t117162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157093_ok,t157094_ok,t157095_ok,t157096_ok,t157097_ok]
  decide +kernel
def t117161 : CertTree := (.conflictDup 1 3 8 10)
theorem t117161_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,7,0,10,4,2] [] [] t117161 = true := by
  decide +kernel
def t117160 : CertTree := (.conflictDup 0 3 6 8)
theorem t117160_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,7,10,0,4,2] [] [] t117160 = true := by
  decide +kernel
def t117159 : CertTree := (.conflictDup 0 3 5 7)
theorem t117159_ok : checkTreeNode 12 85 11 [3,5,9,0,1,10,7,0,0,4,2] [] [] t117159 = true := by
  decide +kernel
def t117158 : CertTree := (.dual 33 [(1,p 0x175ca41c89062873103186),(1,p 0xbae4a0e4473143988),(2,p 0xbae4a0e4473143188),(1,p 0xba6420e3c73143188)] [])
theorem t117158_ok : checkTreeNode 12 85 11 [3,5,9,10,1,0,7,0,0,4,2] [] [] t117158 = true := by
  decide +kernel
def t117157 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117157_ok : checkTreeNode 12 85 11 [3,5,9,0,1,0,7,0,0,4,2] [10] [] t117157 = true := by
  decide +kernel
def t117156 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t117156_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,0,9,10,4,2] [] [] t117156 = true := by
  decide +kernel
def t117155 : CertTree := (.branch false t157089 [(3,t157090),(5,t157091),(8,t157092)])
theorem t117155_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,10,9,0,4,2] [] [] t117155 = true := by
  dsimp only [t117155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157089_ok,t157090_ok,t157091_ok,t157092_ok]
  decide +kernel
def t117154 : CertTree := (.advance 4 6 t157088)
theorem t117154_ok : checkTreeNode 12 85 11 [3,5,7,0,1,10,0,9,0,4,2] [] [] t117154 = true := by
  dsimp only [t117154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157088_ok]
  decide +kernel
def t117153 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t117153_ok : checkTreeNode 12 85 11 [3,5,7,10,1,0,0,9,0,4,2] [] [] t117153 = true := by
  decide +kernel
def t117152 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117152_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,0,9,0,4,2] [10] [] t117152 = true := by
  decide +kernel
def t117151 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t117151_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,9,0,10,4,2] [] [] t117151 = true := by
  decide +kernel
def t117150 : CertTree := (.branch false t157084 [(3,t157085),(5,t157086),(8,t157087)])
theorem t117150_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,9,10,0,4,2] [] [] t117150 = true := by
  dsimp only [t117150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157084_ok,t157085_ok,t157086_ok,t157087_ok]
  decide +kernel
def t117149 : CertTree := (.dual 4 [(1,p 0x1744841c2908),(1,p 0x4c84202908),(1,p 0x4210)] [])
theorem t117149_ok : checkTreeNode 12 85 11 [3,5,7,0,1,10,9,0,0,4,2] [] [] t117149 = true := by
  decide +kernel
def t117148 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t117148_ok : checkTreeNode 12 85 11 [3,5,7,10,1,0,9,0,0,4,2] [] [] t117148 = true := by
  decide +kernel
def t117147 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117147_ok : checkTreeNode 12 85 11 [3,5,7,0,1,0,9,0,0,4,2] [10] [] t117147 = true := by
  decide +kernel
def t78204 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t78204_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,0,7,9,4,2] [] [] t78204 = true := by
  decide +kernel
def t78203 : CertTree := (.branch false t117181 [(2,t117182),(3,t117183),(5,t117184),(8,t117185)])
theorem t78203_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,9,7,0,4,2] [] [] t78203 = true := by
  dsimp only [t78203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117181_ok,t117182_ok,t117183_ok,t117184_ok,t117185_ok]
  decide +kernel
def t78202 : CertTree := (.advance 4 6 t117180)
theorem t78202_ok : checkTreeNode 12 85 10 [3,5,0,0,1,9,0,7,0,4,2] [] [] t78202 = true := by
  dsimp only [t78202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117180_ok]
  decide +kernel
def t78201 : CertTree := (.advance 3 5 t117179)
theorem t78201_ok : checkTreeNode 12 85 10 [3,5,0,9,1,0,0,7,0,4,2] [] [] t78201 = true := by
  dsimp only [t78201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117179_ok]
  decide +kernel
def t78200 : CertTree := (.branch false t117174 [(3,t117175),(5,t117176),(6,t117177),(8,t117178)])
theorem t78200_ok : checkTreeNode 12 85 10 [3,5,9,0,1,0,0,7,0,4,2] [] [] t78200 = true := by
  dsimp only [t78200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117174_ok,t117175_ok,t117176_ok,t117177_ok,t117178_ok]
  decide +kernel
def t78199 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t78199_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,0,7,0,4,2] [9] [] t78199 = true := by
  decide +kernel
def t78198 : CertTree := (.branch false t117169 [(2,t117170),(3,t117171),(5,t117172),(7,t117173)])
theorem t78198_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,7,0,9,4,2] [] [] t78198 = true := by
  dsimp only [t78198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117169_ok,t117170_ok,t117171_ok,t117172_ok,t117173_ok]
  decide +kernel
def t78197 : CertTree := (.branch false t117164 [(2,t117165),(3,t117166),(5,t117167),(8,t117168)])
theorem t78197_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,7,9,0,4,2] [] [] t78197 = true := by
  dsimp only [t78197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117164_ok,t117165_ok,t117166_ok,t117167_ok,t117168_ok]
  decide +kernel
def t78196 : CertTree := (.advance 4 6 t117163)
theorem t78196_ok : checkTreeNode 12 85 10 [3,5,0,0,1,9,7,0,0,4,2] [] [] t78196 = true := by
  dsimp only [t78196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117163_ok]
  decide +kernel
def t78195 : CertTree := (.advance 3 5 t117162)
theorem t78195_ok : checkTreeNode 12 85 10 [3,5,0,9,1,0,7,0,0,4,2] [] [] t78195 = true := by
  dsimp only [t78195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117162_ok]
  decide +kernel
def t78194 : CertTree := (.branch false t117157 [(3,t117158),(5,t117159),(7,t117160),(8,t117161)])
theorem t78194_ok : checkTreeNode 12 85 10 [3,5,9,0,1,0,7,0,0,4,2] [] [] t78194 = true := by
  dsimp only [t78194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117157_ok,t117158_ok,t117159_ok,t117160_ok,t117161_ok]
  decide +kernel
def t78193 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78193_ok : checkTreeNode 12 85 10 [3,5,0,0,1,0,7,0,0,4,2] [9] [] t78193 = true := by
  decide +kernel
def t78192 : CertTree := (.conflictDup 0 3 8 11)
theorem t78192_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,0,0,9,4,2] [] [] t78192 = true := by
  decide +kernel
def t78191 : CertTree := (.branch false t117152 [(3,t117153),(5,t117154),(6,t117155),(8,t117156)])
theorem t78191_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,0,9,0,4,2] [] [] t78191 = true := by
  dsimp only [t78191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117152_ok,t117153_ok,t117154_ok,t117155_ok,t117156_ok]
  decide +kernel
def t78190 : CertTree := (.branch false t117147 [(3,t117148),(5,t117149),(7,t117150),(8,t117151)])
theorem t78190_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,9,0,0,4,2] [] [] t78190 = true := by
  dsimp only [t78190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117147_ok,t117148_ok,t117149_ok,t117150_ok,t117151_ok]
  decide +kernel
def t78189 : CertTree := (.dual 2 [(1,p 0x1344739c2908),(1,p 0x9a239ce)] [])
theorem t78189_ok : checkTreeNode 12 85 10 [3,5,7,0,1,9,0,0,0,4,2] [] [] t78189 = true := by
  decide +kernel
def t78188 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t78188_ok : checkTreeNode 12 85 10 [3,5,7,9,1,0,0,0,0,4,2] [] [] t78188 = true := by
  decide +kernel
def t78187 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t78187_ok : checkTreeNode 12 85 10 [3,5,7,0,1,0,0,0,0,4,2] [9] [] t78187 = true := by
  decide +kernel
def t42475 : CertTree := (.branch false t78199 [(2,t78200),(3,t78201),(5,t78202),(6,t78203),(8,t78204)])
theorem t42475_ok : checkTreeNode 12 85 9 [3,5,0,0,1,0,0,7,0,4,2] [] [] t42475 = true := by
  dsimp only [t42475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78199_ok,t78200_ok,t78201_ok,t78202_ok,t78203_ok,t78204_ok]
  decide +kernel
def t42474 : CertTree := (.branch false t78193 [(2,t78194),(3,t78195),(5,t78196),(7,t78197),(8,t78198)])
theorem t42474_ok : checkTreeNode 12 85 9 [3,5,0,0,1,0,7,0,0,4,2] [] [] t42474 = true := by
  dsimp only [t42474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78193_ok,t78194_ok,t78195_ok,t78196_ok,t78197_ok,t78198_ok]
  decide +kernel
def t42473 : CertTree := (.branch false t78187 [(3,t78188),(5,t78189),(6,t78190),(7,t78191),(8,t78192)])
theorem t42473_ok : checkTreeNode 12 85 9 [3,5,7,0,1,0,0,0,0,4,2] [] [] t42473 = true := by
  dsimp only [t42473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78187_ok,t78188_ok,t78189_ok,t78190_ok,t78191_ok,t78192_ok]
  decide +kernel
def t21298 : CertTree := (.dual 4 [(1,p 0x4d134631458e18c4),(1,p 0x44f34631458e18c4),(1,p 0x39ce)] [])
theorem t21298_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,0,0,7,4,2] [] [] t21298 = true := by
  decide +kernel
def t21297 : CertTree := (.advance 0 2 t42475)
theorem t21297_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,0,7,0,4,2] [] [] t21297 = true := by
  dsimp only [t21297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42475_ok]
  decide +kernel
def t21296 : CertTree := (.advance 0 2 t42474)
theorem t21296_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,7,0,0,4,2] [] [] t21296 = true := by
  dsimp only [t21296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42474_ok]
  decide +kernel
def t21295 : CertTree := (.conflictDup 0 2 4 6)
theorem t21295_ok : checkTreeNode 12 85 8 [3,5,0,0,1,7,0,0,0,4,2] [] [] t21295 = true := by
  decide +kernel
def t21294 : CertTree := (.conflictDup 0 2 3 5)
theorem t21294_ok : checkTreeNode 12 85 8 [3,5,0,7,1,0,0,0,0,4,2] [] [] t21294 = true := by
  decide +kernel
def t21293 : CertTree := (.advance 0 2 t42473)
theorem t21293_ok : checkTreeNode 12 85 8 [3,5,7,0,1,0,0,0,0,4,2] [] [] t21293 = true := by
  dsimp only [t21293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42473_ok]
  decide +kernel
def t21292 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t21292_ok : checkTreeNode 12 85 8 [3,5,0,0,1,0,0,0,0,4,2] [7] [] t21292 = true := by
  decide +kernel
def t10181 : CertTree := (.branch false t21292 [(2,t21293),(3,t21294),(5,t21295),(6,t21296),(7,t21297),(8,t21298)])
theorem t10181_ok : checkTreeNode 12 85 7 [3,5,0,0,1,0,0,0,0,4,2] [] [] t10181 = true := by
  dsimp only [t10181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21292_ok,t21293_ok,t21294_ok,t21295_ok,t21296_ok,t21297_ok,t21298_ok]
  decide +kernel
def t4096 : CertTree := (.advance 9 11 t10181)
theorem t4096_ok : checkTreeNode 12 85 6 [3,5,0,0,1,0,0,0,0,4,2] [] [] t4096 = true := by
  dsimp only [t4096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10181_ok]
  decide +kernel
end Pure12L85
