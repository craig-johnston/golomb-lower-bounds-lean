import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207766 : CertTree := (.conflictDup 1 3 8 11)
theorem t207766_ok : checkTreeNode 12 85 15 [2,4,14,1,12,11,9,7,10,5,3] [] [] t207766 = true := by
  decide +kernel
def t207765 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207765_ok : checkTreeNode 12 85 15 [2,4,0,1,12,11,9,7,10,5,3] [14] [] t207765 = true := by
  decide +kernel
def t201006 : CertTree := (.conflictDup 3 6 7 11)
theorem t201006_ok : checkTreeNode 12 85 14 [2,4,0,1,13,11,9,10,7,5,3] [] [] t201006 = true := by
  decide +kernel
def t201005 : CertTree := (.conflictDup 1 3 7 9)
theorem t201005_ok : checkTreeNode 12 85 14 [2,4,13,1,0,11,9,10,7,5,3] [] [] t201005 = true := by
  decide +kernel
def t201004 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201004_ok : checkTreeNode 12 85 14 [2,4,0,1,0,11,9,10,7,5,3] [13] [] t201004 = true := by
  decide +kernel
def t201003 : CertTree := (.conflictDup 4 6 7 10)
theorem t201003_ok : checkTreeNode 12 85 14 [2,4,0,1,13,10,9,11,7,5,3] [] [] t201003 = true := by
  decide +kernel
def t201002 : CertTree := (.conflictDup 1 4 7 9)
theorem t201002_ok : checkTreeNode 12 85 14 [2,4,13,1,0,10,9,11,7,5,3] [] [] t201002 = true := by
  decide +kernel
def t201001 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t201001_ok : checkTreeNode 12 85 14 [2,4,0,1,0,10,9,11,7,5,3] [13] [] t201001 = true := by
  decide +kernel
def t201000 : CertTree := (.conflictDup 4 6 7 10)
theorem t201000_ok : checkTreeNode 12 85 14 [2,4,0,1,13,9,11,10,7,5,3] [] [] t201000 = true := by
  decide +kernel
def t200999 : CertTree := (.conflictDup 1 3 7 9)
theorem t200999_ok : checkTreeNode 12 85 14 [2,4,13,1,0,9,11,10,7,5,3] [] [] t200999 = true := by
  decide +kernel
def t200998 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200998_ok : checkTreeNode 12 85 14 [2,4,0,1,0,9,11,10,7,5,3] [13] [] t200998 = true := by
  decide +kernel
def t200997 : CertTree := (.conflictDup 3 6 7 10)
theorem t200997_ok : checkTreeNode 12 85 14 [2,4,0,1,13,9,10,11,7,5,3] [] [] t200997 = true := by
  decide +kernel
def t200996 : CertTree := (.conflictDup 1 4 7 9)
theorem t200996_ok : checkTreeNode 12 85 14 [2,4,13,1,0,9,10,11,7,5,3] [] [] t200996 = true := by
  decide +kernel
def t200995 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200995_ok : checkTreeNode 12 85 14 [2,4,0,1,0,9,10,11,7,5,3] [13] [] t200995 = true := by
  decide +kernel
def t200994 : CertTree := (.branch false t207765 [(2,t207766)])
theorem t200994_ok : checkTreeNode 12 85 14 [2,4,0,1,12,11,9,7,10,5,3] [] [] t200994 = true := by
  dsimp only [t200994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207765_ok,t207766_ok]
  decide +kernel
def t200993 : CertTree := (.conflictDup 4 6 8 11)
theorem t200993_ok : checkTreeNode 12 85 14 [2,4,0,1,11,10,9,7,13,5,3] [] [] t200993 = true := by
  decide +kernel
def t200992 : CertTree := (.conflictDup 0 3 5 7)
theorem t200992_ok : checkTreeNode 12 85 14 [2,4,13,1,11,10,9,7,0,5,3] [] [] t200992 = true := by
  decide +kernel
def t200991 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200991_ok : checkTreeNode 12 85 14 [2,4,0,1,11,10,9,7,0,5,3] [13] [] t200991 = true := by
  decide +kernel
def t200990 : CertTree := (.conflictDup 5 7 8 11)
theorem t200990_ok : checkTreeNode 12 85 14 [2,4,0,1,10,12,9,7,13,5,3] [] [] t200990 = true := by
  decide +kernel
def t200989 : CertTree := (.conflictDup 1 5 5 8)
theorem t200989_ok : checkTreeNode 12 85 14 [2,4,13,1,10,12,9,7,0,5,3] [] [] t200989 = true := by
  decide +kernel
def t200988 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200988_ok : checkTreeNode 12 85 14 [2,4,0,1,10,12,9,7,0,5,3] [13] [] t200988 = true := by
  decide +kernel
def t200987 : CertTree := (.conflictDup 5 7 7 10)
theorem t200987_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,13,7,10,5,3] [] [] t200987 = true := by
  decide +kernel
def t200986 : CertTree := (.conflictDup 1 4 8 11)
theorem t200986_ok : checkTreeNode 12 85 14 [2,4,13,1,11,9,0,7,10,5,3] [] [] t200986 = true := by
  decide +kernel
def t200985 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200985_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,0,7,10,5,3] [13] [] t200985 = true := by
  decide +kernel
def t200984 : CertTree := (.conflictDup 3 6 8 11)
theorem t200984_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,10,7,13,5,3] [] [] t200984 = true := by
  decide +kernel
def t200983 : CertTree := (.conflictDup 1 3 6 8)
theorem t200983_ok : checkTreeNode 12 85 14 [2,4,13,1,11,9,10,7,0,5,3] [] [] t200983 = true := by
  decide +kernel
def t200982 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200982_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,10,7,0,5,3] [13] [] t200982 = true := by
  decide +kernel
def t200981 : CertTree := (.conflictDup 3 7 7 11)
theorem t200981_ok : checkTreeNode 12 85 14 [2,4,0,1,10,12,7,13,9,5,3] [] [] t200981 = true := by
  decide +kernel
def t200980 : CertTree := (.conflictDup 1 3 8 11)
theorem t200980_ok : checkTreeNode 12 85 14 [2,4,13,1,10,12,7,0,9,5,3] [] [] t200980 = true := by
  decide +kernel
def t200979 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200979_ok : checkTreeNode 12 85 14 [2,4,0,1,10,12,7,0,9,5,3] [13] [] t200979 = true := by
  decide +kernel
def t200978 : CertTree := (.conflictDup 4 6 8 11)
theorem t200978_ok : checkTreeNode 12 85 14 [2,4,0,1,11,10,7,9,13,5,3] [] [] t200978 = true := by
  decide +kernel
def t200977 : CertTree := (.conflictDup 1 3 5 7)
theorem t200977_ok : checkTreeNode 12 85 14 [2,4,13,1,11,10,7,9,0,5,3] [] [] t200977 = true := by
  decide +kernel
def t200976 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200976_ok : checkTreeNode 12 85 14 [2,4,0,1,11,10,7,9,0,5,3] [13] [] t200976 = true := by
  decide +kernel
def t200975 : CertTree := (.conflictDup 3 7 7 11)
theorem t200975_ok : checkTreeNode 12 85 14 [2,4,0,1,10,12,7,9,13,5,3] [] [] t200975 = true := by
  decide +kernel
def t200974 : CertTree := (.conflictDup 1 5 5 8)
theorem t200974_ok : checkTreeNode 12 85 14 [2,4,13,1,10,12,7,9,0,5,3] [] [] t200974 = true := by
  decide +kernel
def t200973 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200973_ok : checkTreeNode 12 85 14 [2,4,0,1,10,12,7,9,0,5,3] [13] [] t200973 = true := by
  decide +kernel
def t200972 : CertTree := (.conflictDup 3 7 7 10)
theorem t200972_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,7,13,10,5,3] [] [] t200972 = true := by
  decide +kernel
def t200971 : CertTree := (.conflictDup 1 4 8 11)
theorem t200971_ok : checkTreeNode 12 85 14 [2,4,13,1,11,9,7,0,10,5,3] [] [] t200971 = true := by
  decide +kernel
def t200970 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200970_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,7,0,10,5,3] [13] [] t200970 = true := by
  decide +kernel
def t200969 : CertTree := (.conflictDup 3 6 8 11)
theorem t200969_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,7,10,13,5,3] [] [] t200969 = true := by
  decide +kernel
def t200968 : CertTree := (.conflictDup 1 3 6 8)
theorem t200968_ok : checkTreeNode 12 85 14 [2,4,13,1,11,9,7,10,0,5,3] [] [] t200968 = true := by
  decide +kernel
def t200967 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200967_ok : checkTreeNode 12 85 14 [2,4,0,1,11,9,7,10,0,5,3] [13] [] t200967 = true := by
  decide +kernel
def t200966 : CertTree := (.conflictDup 6 8 8 11)
theorem t200966_ok : checkTreeNode 12 85 14 [2,4,0,1,10,7,12,9,13,5,3] [] [] t200966 = true := by
  decide +kernel
def t200965 : CertTree := (.conflictDup 1 5 5 8)
theorem t200965_ok : checkTreeNode 12 85 14 [2,4,13,1,10,7,12,9,0,5,3] [] [] t200965 = true := by
  decide +kernel
def t200964 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200964_ok : checkTreeNode 12 85 14 [2,4,0,1,10,7,12,9,0,5,3] [13] [] t200964 = true := by
  decide +kernel
def t200963 : CertTree := (.conflictDup 6 8 8 11)
theorem t200963_ok : checkTreeNode 12 85 14 [2,4,0,1,10,7,9,12,13,5,3] [] [] t200963 = true := by
  decide +kernel
def t200962 : CertTree := (.conflictDup 1 5 5 8)
theorem t200962_ok : checkTreeNode 12 85 14 [2,4,13,1,10,7,9,12,0,5,3] [] [] t200962 = true := by
  decide +kernel
def t200961 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200961_ok : checkTreeNode 12 85 14 [2,4,0,1,10,7,9,12,0,5,3] [13] [] t200961 = true := by
  decide +kernel
def t185100 : CertTree := (.branch false t201004 [(2,t201005),(4,t201006)])
theorem t185100_ok : checkTreeNode 12 85 13 [2,4,0,1,0,11,9,10,7,5,3] [] [] t185100 = true := by
  dsimp only [t185100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201004_ok,t201005_ok,t201006_ok]
  decide +kernel
def t185099 : CertTree := (.branch false t201001 [(2,t201002),(4,t201003)])
theorem t185099_ok : checkTreeNode 12 85 13 [2,4,0,1,0,10,9,11,7,5,3] [] [] t185099 = true := by
  dsimp only [t185099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201001_ok,t201002_ok,t201003_ok]
  decide +kernel
def t185098 : CertTree := (.branch false t200998 [(2,t200999),(4,t201000)])
theorem t185098_ok : checkTreeNode 12 85 13 [2,4,0,1,0,9,11,10,7,5,3] [] [] t185098 = true := by
  dsimp only [t185098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200998_ok,t200999_ok,t201000_ok]
  decide +kernel
def t185097 : CertTree := (.branch false t200995 [(2,t200996),(4,t200997)])
theorem t185097_ok : checkTreeNode 12 85 13 [2,4,0,1,0,9,10,11,7,5,3] [] [] t185097 = true := by
  dsimp only [t185097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200995_ok,t200996_ok,t200997_ok]
  decide +kernel
def t185096 : CertTree := (.advance 3 5 t200994)
theorem t185096_ok : checkTreeNode 12 85 13 [2,4,0,1,12,11,9,7,10,5,3] [] [] t185096 = true := by
  dsimp only [t185096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200994_ok]
  decide +kernel
def t185095 : CertTree := (.conflictDup 0 3 8 11)
theorem t185095_ok : checkTreeNode 12 85 13 [2,4,12,1,0,11,9,7,10,5,3] [] [] t185095 = true := by
  decide +kernel
def t185094 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185094_ok : checkTreeNode 12 85 13 [2,4,0,1,0,11,9,7,10,5,3] [12] [] t185094 = true := by
  decide +kernel
def t185093 : CertTree := (.branch false t200991 [(2,t200992),(8,t200993)])
theorem t185093_ok : checkTreeNode 12 85 13 [2,4,0,1,11,10,9,7,0,5,3] [] [] t185093 = true := by
  dsimp only [t185093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200991_ok,t200992_ok,t200993_ok]
  decide +kernel
def t185092 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t185092_ok : checkTreeNode 12 85 13 [2,4,0,1,10,0,9,7,12,5,3] [] [] t185092 = true := by
  decide +kernel
def t185091 : CertTree := (.branch false t200988 [(2,t200989),(8,t200990)])
theorem t185091_ok : checkTreeNode 12 85 13 [2,4,0,1,10,12,9,7,0,5,3] [] [] t185091 = true := by
  dsimp only [t185091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200988_ok,t200989_ok,t200990_ok]
  decide +kernel
def t185090 : CertTree := (.conflictDup 1 3 6 8)
theorem t185090_ok : checkTreeNode 12 85 13 [2,4,12,1,10,0,9,7,0,5,3] [] [] t185090 = true := by
  decide +kernel
def t185089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185089_ok : checkTreeNode 12 85 13 [2,4,0,1,10,0,9,7,0,5,3] [12] [] t185089 = true := by
  decide +kernel
def t185088 : CertTree := (.branch false t200985 [(2,t200986),(6,t200987)])
theorem t185088_ok : checkTreeNode 12 85 13 [2,4,0,1,11,9,0,7,10,5,3] [] [] t185088 = true := by
  dsimp only [t185088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200985_ok,t200986_ok,t200987_ok]
  decide +kernel
def t185087 : CertTree := (.branch false t200982 [(2,t200983),(8,t200984)])
theorem t185087_ok : checkTreeNode 12 85 13 [2,4,0,1,11,9,10,7,0,5,3] [] [] t185087 = true := by
  dsimp only [t185087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200982_ok,t200983_ok,t200984_ok]
  decide +kernel
def t185086 : CertTree := (.conflictDup 3 6 8 11)
theorem t185086_ok : checkTreeNode 12 85 13 [2,4,0,1,10,9,0,7,12,5,3] [] [] t185086 = true := by
  decide +kernel
def t185085 : CertTree := (.conflictDup 4 6 6 8)
theorem t185085_ok : checkTreeNode 12 85 13 [2,4,0,1,10,9,12,7,0,5,3] [] [] t185085 = true := by
  decide +kernel
def t185084 : CertTree := (.conflictDup 0 4 4 6)
theorem t185084_ok : checkTreeNode 12 85 13 [2,4,12,1,10,9,0,7,0,5,3] [] [] t185084 = true := by
  decide +kernel
def t185083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185083_ok : checkTreeNode 12 85 13 [2,4,0,1,10,9,0,7,0,5,3] [12] [] t185083 = true := by
  decide +kernel
def t185082 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t185082_ok : checkTreeNode 12 85 13 [2,4,0,1,10,0,7,12,9,5,3] [] [] t185082 = true := by
  decide +kernel
def t185081 : CertTree := (.branch false t200979 [(2,t200980),(7,t200981)])
theorem t185081_ok : checkTreeNode 12 85 13 [2,4,0,1,10,12,7,0,9,5,3] [] [] t185081 = true := by
  dsimp only [t185081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200979_ok,t200980_ok,t200981_ok]
  decide +kernel
def t185080 : CertTree := (.conflictDup 1 4 8 11)
theorem t185080_ok : checkTreeNode 12 85 13 [2,4,12,1,10,0,7,0,9,5,3] [] [] t185080 = true := by
  decide +kernel
def t185079 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t185079_ok : checkTreeNode 12 85 13 [2,4,0,1,10,0,7,0,9,5,3] [12] [] t185079 = true := by
  decide +kernel
def t185078 : CertTree := (.branch false t200976 [(2,t200977),(8,t200978)])
theorem t185078_ok : checkTreeNode 12 85 13 [2,4,0,1,11,10,7,9,0,5,3] [] [] t185078 = true := by
  dsimp only [t185078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200976_ok,t200977_ok,t200978_ok]
  decide +kernel
def t185077 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2)] [])
theorem t185077_ok : checkTreeNode 12 85 13 [2,4,0,1,10,0,7,9,12,5,3] [] [] t185077 = true := by
  decide +kernel
def t185076 : CertTree := (.branch false t200973 [(2,t200974),(8,t200975)])
theorem t185076_ok : checkTreeNode 12 85 13 [2,4,0,1,10,12,7,9,0,5,3] [] [] t185076 = true := by
  dsimp only [t185076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200973_ok,t200974_ok,t200975_ok]
  decide +kernel
def t185075 : CertTree := (.conflictDup 1 3 6 8)
theorem t185075_ok : checkTreeNode 12 85 13 [2,4,12,1,10,0,7,9,0,5,3] [] [] t185075 = true := by
  decide +kernel
def t185074 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t185074_ok : checkTreeNode 12 85 13 [2,4,0,1,10,0,7,9,0,5,3] [12] [] t185074 = true := by
  decide +kernel
def t185073 : CertTree := (.branch false t200970 [(2,t200971),(7,t200972)])
theorem t185073_ok : checkTreeNode 12 85 13 [2,4,0,1,11,9,7,0,10,5,3] [] [] t185073 = true := by
  dsimp only [t185073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200970_ok,t200971_ok,t200972_ok]
  decide +kernel
def t185072 : CertTree := (.branch false t200967 [(2,t200968),(8,t200969)])
theorem t185072_ok : checkTreeNode 12 85 13 [2,4,0,1,11,9,7,10,0,5,3] [] [] t185072 = true := by
  dsimp only [t185072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200967_ok,t200968_ok,t200969_ok]
  decide +kernel
def t185071 : CertTree := (.conflictDup 3 6 8 11)
theorem t185071_ok : checkTreeNode 12 85 13 [2,4,0,1,10,9,7,0,12,5,3] [] [] t185071 = true := by
  decide +kernel
def t185070 : CertTree := (.conflictDup 4 6 6 8)
theorem t185070_ok : checkTreeNode 12 85 13 [2,4,0,1,10,9,7,12,0,5,3] [] [] t185070 = true := by
  decide +kernel
def t185069 : CertTree := (.conflictDup 1 3 5 7)
theorem t185069_ok : checkTreeNode 12 85 13 [2,4,12,1,10,9,7,0,0,5,3] [] [] t185069 = true := by
  decide +kernel
def t185068 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185068_ok : checkTreeNode 12 85 13 [2,4,0,1,10,9,7,0,0,5,3] [12] [] t185068 = true := by
  decide +kernel
def t185067 : CertTree := (.conflictDup 4 6 7 9)
theorem t185067_ok : checkTreeNode 12 85 13 [2,4,0,1,12,7,11,10,9,5,3] [] [] t185067 = true := by
  decide +kernel
def t185066 : CertTree := (.conflictDup 1 4 8 11)
theorem t185066_ok : checkTreeNode 12 85 13 [2,4,12,1,0,7,11,10,9,5,3] [] [] t185066 = true := by
  decide +kernel
def t185065 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185065_ok : checkTreeNode 12 85 13 [2,4,0,1,0,7,11,10,9,5,3] [12] [] t185065 = true := by
  decide +kernel
def t185064 : CertTree := (.conflictDup 4 6 8 10)
theorem t185064_ok : checkTreeNode 12 85 13 [2,4,0,1,10,7,0,9,12,5,3] [] [] t185064 = true := by
  decide +kernel
def t185063 : CertTree := (.branch false t200964 [(2,t200965),(8,t200966)])
theorem t185063_ok : checkTreeNode 12 85 13 [2,4,0,1,10,7,12,9,0,5,3] [] [] t185063 = true := by
  dsimp only [t185063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200964_ok,t200965_ok,t200966_ok]
  decide +kernel
def t185062 : CertTree := (.conflictDup 1 4 4 6)
theorem t185062_ok : checkTreeNode 12 85 13 [2,4,12,1,10,7,0,9,0,5,3] [] [] t185062 = true := by
  decide +kernel
def t185061 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t185061_ok : checkTreeNode 12 85 13 [2,4,0,1,10,7,0,9,0,5,3] [12] [] t185061 = true := by
  decide +kernel
def t185060 : CertTree := (.conflictDup 3 7 7 11)
theorem t185060_ok : checkTreeNode 12 85 13 [2,4,0,1,12,7,9,11,10,5,3] [] [] t185060 = true := by
  decide +kernel
def t185059 : CertTree := (.conflictDup 0 3 8 11)
theorem t185059_ok : checkTreeNode 12 85 13 [2,4,12,1,0,7,9,11,10,5,3] [] [] t185059 = true := by
  decide +kernel
def t185058 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185058_ok : checkTreeNode 12 85 13 [2,4,0,1,0,7,9,11,10,5,3] [12] [] t185058 = true := by
  decide +kernel
def t185057 : CertTree := (.conflictDup 4 6 8 10)
theorem t185057_ok : checkTreeNode 12 85 13 [2,4,0,1,10,7,9,0,12,5,3] [] [] t185057 = true := by
  decide +kernel
def t185056 : CertTree := (.branch false t200961 [(2,t200962),(8,t200963)])
theorem t185056_ok : checkTreeNode 12 85 13 [2,4,0,1,10,7,9,12,0,5,3] [] [] t185056 = true := by
  dsimp only [t185056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200961_ok,t200962_ok,t200963_ok]
  decide +kernel
def t185055 : CertTree := (.conflictDup 1 3 5 7)
theorem t185055_ok : checkTreeNode 12 85 13 [2,4,12,1,10,7,9,0,0,5,3] [] [] t185055 = true := by
  decide +kernel
def t185054 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185054_ok : checkTreeNode 12 85 13 [2,4,0,1,10,7,9,0,0,5,3] [12] [] t185054 = true := by
  decide +kernel
def t156144 : CertTree := (.advance 8 10 t185100)
theorem t156144_ok : checkTreeNode 12 85 12 [2,4,0,1,0,11,9,10,7,5,3] [] [] t156144 = true := by
  dsimp only [t156144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185100_ok]
  decide +kernel
def t156143 : CertTree := (.conflictDup 3 5 8 10)
theorem t156143_ok : checkTreeNode 12 85 12 [2,4,0,1,11,0,9,10,7,5,3] [] [] t156143 = true := by
  decide +kernel
def t156142 : CertTree := (.conflictDup 1 3 8 11)
theorem t156142_ok : checkTreeNode 12 85 12 [2,4,11,1,0,0,9,10,7,5,3] [] [] t156142 = true := by
  decide +kernel
def t156141 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t156141_ok : checkTreeNode 12 85 12 [2,4,0,1,0,0,9,10,7,5,3] [11] [] t156141 = true := by
  decide +kernel
def t156140 : CertTree := (.advance 8 10 t185099)
theorem t156140_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,9,11,7,5,3] [] [] t156140 = true := by
  dsimp only [t156140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185099_ok]
  decide +kernel
def t156139 : CertTree := (.conflictDup 3 5 8 10)
theorem t156139_ok : checkTreeNode 12 85 12 [2,4,0,1,11,10,9,0,7,5,3] [] [] t156139 = true := by
  decide +kernel
def t156138 : CertTree := (.conflictDup 1 3 8 11)
theorem t156138_ok : checkTreeNode 12 85 12 [2,4,11,1,0,10,9,0,7,5,3] [] [] t156138 = true := by
  decide +kernel
def t156137 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156137_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,9,0,7,5,3] [11] [] t156137 = true := by
  decide +kernel
def t156136 : CertTree := (.advance 8 10 t185098)
theorem t156136_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,11,10,7,5,3] [] [] t156136 = true := by
  dsimp only [t156136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185098_ok]
  decide +kernel
def t156135 : CertTree := (.conflictDup 3 5 8 10)
theorem t156135_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,0,10,7,5,3] [] [] t156135 = true := by
  decide +kernel
def t156134 : CertTree := (.conflictDup 1 3 8 11)
theorem t156134_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,0,10,7,5,3] [] [] t156134 = true := by
  decide +kernel
def t156133 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156133_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,0,10,7,5,3] [11] [] t156133 = true := by
  decide +kernel
def t156132 : CertTree := (.advance 8 10 t185097)
theorem t156132_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,10,11,7,5,3] [] [] t156132 = true := by
  dsimp only [t156132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185097_ok]
  decide +kernel
def t156131 : CertTree := (.conflictDup 3 5 8 10)
theorem t156131_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,10,0,7,5,3] [] [] t156131 = true := by
  decide +kernel
def t156130 : CertTree := (.conflictDup 1 3 8 11)
theorem t156130_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,10,0,7,5,3] [] [] t156130 = true := by
  decide +kernel
def t156129 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156129_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,10,0,7,5,3] [11] [] t156129 = true := by
  decide +kernel
def t156128 : CertTree := (.conflictDup 5 7 7 10)
theorem t156128_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,11,7,9,5,3] [] [] t156128 = true := by
  decide +kernel
def t156127 : CertTree := (.conflictDup 4 6 7 10)
theorem t156127_ok : checkTreeNode 12 85 12 [2,4,0,1,11,10,0,7,9,5,3] [] [] t156127 = true := by
  decide +kernel
def t156126 : CertTree := (.conflictDup 0 3 8 11)
theorem t156126_ok : checkTreeNode 12 85 12 [2,4,11,1,0,10,0,7,9,5,3] [] [] t156126 = true := by
  decide +kernel
def t156125 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156125_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,0,7,9,5,3] [11] [] t156125 = true := by
  decide +kernel
def t156124 : CertTree := (.branch false t185094 [(2,t185095),(4,t185096)])
theorem t156124_ok : checkTreeNode 12 85 12 [2,4,0,1,0,11,9,7,10,5,3] [] [] t156124 = true := by
  dsimp only [t156124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185094_ok,t185095_ok,t185096_ok]
  decide +kernel
def t156123 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t156123_ok : checkTreeNode 12 85 12 [2,4,0,1,11,0,9,7,10,5,3] [] [] t156123 = true := by
  decide +kernel
def t156122 : CertTree := (.conflictDup 0 4 8 11)
theorem t156122_ok : checkTreeNode 12 85 12 [2,4,11,1,0,0,9,7,10,5,3] [] [] t156122 = true := by
  decide +kernel
def t156121 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t156121_ok : checkTreeNode 12 85 12 [2,4,0,1,0,0,9,7,10,5,3] [11] [] t156121 = true := by
  decide +kernel
def t156120 : CertTree := (.conflictDup 5 7 8 11)
theorem t156120_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,9,7,11,5,3] [] [] t156120 = true := by
  decide +kernel
def t156119 : CertTree := (.advance 3 5 t185093)
theorem t156119_ok : checkTreeNode 12 85 12 [2,4,0,1,11,10,9,7,0,5,3] [] [] t156119 = true := by
  dsimp only [t156119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185093_ok]
  decide +kernel
def t156118 : CertTree := (.conflictDup 1 4 6 8)
theorem t156118_ok : checkTreeNode 12 85 12 [2,4,11,1,0,10,9,7,0,5,3] [] [] t156118 = true := by
  decide +kernel
def t156117 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156117_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,9,7,0,5,3] [11] [] t156117 = true := by
  decide +kernel
def t156116 : CertTree := (.branch false t185089 [(2,t185090),(5,t185091),(8,t185092)])
theorem t156116_ok : checkTreeNode 12 85 12 [2,4,0,1,10,0,9,7,0,5,3] [] [] t156116 = true := by
  dsimp only [t156116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185089_ok,t185090_ok,t185091_ok,t185092_ok]
  decide +kernel
def t156115 : CertTree := (.conflictDup 6 8 8 11)
theorem t156115_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,11,7,10,5,3] [] [] t156115 = true := by
  decide +kernel
def t156114 : CertTree := (.advance 3 5 t185088)
theorem t156114_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,0,7,10,5,3] [] [] t156114 = true := by
  dsimp only [t156114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185088_ok]
  decide +kernel
def t156113 : CertTree := (.conflictDup 0 4 8 11)
theorem t156113_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,0,7,10,5,3] [] [] t156113 = true := by
  decide +kernel
def t156112 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156112_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,0,7,10,5,3] [11] [] t156112 = true := by
  decide +kernel
def t156111 : CertTree := (.conflictDup 5 7 8 11)
theorem t156111_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,10,7,11,5,3] [] [] t156111 = true := by
  decide +kernel
def t156110 : CertTree := (.advance 3 5 t185087)
theorem t156110_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,10,7,0,5,3] [] [] t156110 = true := by
  dsimp only [t156110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185087_ok]
  decide +kernel
def t156109 : CertTree := (.conflictDup 0 3 6 8)
theorem t156109_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,10,7,0,5,3] [] [] t156109 = true := by
  decide +kernel
def t156108 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156108_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,10,7,0,5,3] [11] [] t156108 = true := by
  decide +kernel
def t156107 : CertTree := (.branch false t185083 [(2,t185084),(6,t185085),(8,t185086)])
theorem t156107_ok : checkTreeNode 12 85 12 [2,4,0,1,10,9,0,7,0,5,3] [] [] t156107 = true := by
  dsimp only [t156107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185083_ok,t185084_ok,t185085_ok,t185086_ok]
  decide +kernel
def t156106 : CertTree := (.branch false t185079 [(2,t185080),(5,t185081),(7,t185082)])
theorem t156106_ok : checkTreeNode 12 85 12 [2,4,0,1,10,0,7,0,9,5,3] [] [] t156106 = true := by
  dsimp only [t156106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185079_ok,t185080_ok,t185081_ok,t185082_ok]
  decide +kernel
def t156105 : CertTree := (.conflictDup 5 7 8 11)
theorem t156105_ok : checkTreeNode 12 85 12 [2,4,0,1,0,11,7,9,10,5,3] [] [] t156105 = true := by
  decide +kernel
def t156104 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t156104_ok : checkTreeNode 12 85 12 [2,4,0,1,11,0,7,9,10,5,3] [] [] t156104 = true := by
  decide +kernel
def t156103 : CertTree := (.conflictDup 0 4 8 11)
theorem t156103_ok : checkTreeNode 12 85 12 [2,4,11,1,0,0,7,9,10,5,3] [] [] t156103 = true := by
  decide +kernel
def t156102 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t156102_ok : checkTreeNode 12 85 12 [2,4,0,1,0,0,7,9,10,5,3] [11] [] t156102 = true := by
  decide +kernel
def t156101 : CertTree := (.conflictDup 6 8 8 10)
theorem t156101_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,7,9,11,5,3] [] [] t156101 = true := by
  decide +kernel
def t156100 : CertTree := (.advance 3 5 t185078)
theorem t156100_ok : checkTreeNode 12 85 12 [2,4,0,1,11,10,7,9,0,5,3] [] [] t156100 = true := by
  dsimp only [t156100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185078_ok]
  decide +kernel
def t156099 : CertTree := (.conflictDup 1 4 6 8)
theorem t156099_ok : checkTreeNode 12 85 12 [2,4,11,1,0,10,7,9,0,5,3] [] [] t156099 = true := by
  decide +kernel
def t156098 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156098_ok : checkTreeNode 12 85 12 [2,4,0,1,0,10,7,9,0,5,3] [11] [] t156098 = true := by
  decide +kernel
def t156097 : CertTree := (.branch false t185074 [(2,t185075),(5,t185076),(8,t185077)])
theorem t156097_ok : checkTreeNode 12 85 12 [2,4,0,1,10,0,7,9,0,5,3] [] [] t156097 = true := by
  dsimp only [t156097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185074_ok,t185075_ok,t185076_ok,t185077_ok]
  decide +kernel
def t156096 : CertTree := (.conflictDup 6 8 8 11)
theorem t156096_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,7,11,10,5,3] [] [] t156096 = true := by
  decide +kernel
def t156095 : CertTree := (.advance 3 5 t185073)
theorem t156095_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,7,0,10,5,3] [] [] t156095 = true := by
  dsimp only [t156095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185073_ok]
  decide +kernel
def t156094 : CertTree := (.conflictDup 0 4 8 11)
theorem t156094_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,7,0,10,5,3] [] [] t156094 = true := by
  decide +kernel
def t156093 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156093_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,7,0,10,5,3] [11] [] t156093 = true := by
  decide +kernel
def t156092 : CertTree := (.conflictDup 5 7 8 10)
theorem t156092_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,7,10,11,5,3] [] [] t156092 = true := by
  decide +kernel
def t156091 : CertTree := (.advance 3 5 t185072)
theorem t156091_ok : checkTreeNode 12 85 12 [2,4,0,1,11,9,7,10,0,5,3] [] [] t156091 = true := by
  dsimp only [t156091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185072_ok]
  decide +kernel
def t156090 : CertTree := (.conflictDup 0 3 6 8)
theorem t156090_ok : checkTreeNode 12 85 12 [2,4,11,1,0,9,7,10,0,5,3] [] [] t156090 = true := by
  decide +kernel
def t156089 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156089_ok : checkTreeNode 12 85 12 [2,4,0,1,0,9,7,10,0,5,3] [11] [] t156089 = true := by
  decide +kernel
def t156088 : CertTree := (.branch false t185068 [(2,t185069),(7,t185070),(8,t185071)])
theorem t156088_ok : checkTreeNode 12 85 12 [2,4,0,1,10,9,7,0,0,5,3] [] [] t156088 = true := by
  dsimp only [t156088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185068_ok,t185069_ok,t185070_ok,t185071_ok]
  decide +kernel
def t156087 : CertTree := (.branch false t185065 [(2,t185066),(4,t185067)])
theorem t156087_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,11,10,9,5,3] [] [] t156087 = true := by
  dsimp only [t156087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185065_ok,t185066_ok,t185067_ok]
  decide +kernel
def t156086 : CertTree := (.conflictDup 3 6 7 9)
theorem t156086_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,0,10,9,5,3] [] [] t156086 = true := by
  decide +kernel
def t156085 : CertTree := (.conflictDup 0 3 8 11)
theorem t156085_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,0,10,9,5,3] [] [] t156085 = true := by
  decide +kernel
def t156084 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156084_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,0,10,9,5,3] [11] [] t156084 = true := by
  decide +kernel
def t156083 : CertTree := (.conflictDup 5 7 8 11)
theorem t156083_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,11,9,10,5,3] [] [] t156083 = true := by
  decide +kernel
def t156082 : CertTree := (.conflictDup 4 6 8 11)
theorem t156082_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,0,9,10,5,3] [] [] t156082 = true := by
  decide +kernel
def t156081 : CertTree := (.conflictDup 0 4 8 11)
theorem t156081_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,0,9,10,5,3] [] [] t156081 = true := by
  decide +kernel
def t156080 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t156080_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,0,9,10,5,3] [11] [] t156080 = true := by
  decide +kernel
def t156079 : CertTree := (.conflictDup 6 8 8 11)
theorem t156079_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,10,9,11,5,3] [] [] t156079 = true := by
  decide +kernel
def t156078 : CertTree := (.conflictDup 3 6 6 8)
theorem t156078_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,10,9,0,5,3] [] [] t156078 = true := by
  decide +kernel
def t156077 : CertTree := (.conflictDup 0 3 5 7)
theorem t156077_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,10,9,0,5,3] [] [] t156077 = true := by
  decide +kernel
def t156076 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156076_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,10,9,0,5,3] [11] [] t156076 = true := by
  decide +kernel
def t156075 : CertTree := (.branch false t185061 [(2,t185062),(6,t185063),(8,t185064)])
theorem t156075_ok : checkTreeNode 12 85 12 [2,4,0,1,10,7,0,9,0,5,3] [] [] t156075 = true := by
  dsimp only [t156075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185061_ok,t185062_ok,t185063_ok,t185064_ok]
  decide +kernel
def t156074 : CertTree := (.branch false t185058 [(2,t185059),(4,t185060)])
theorem t156074_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,11,10,5,3] [] [] t156074 = true := by
  dsimp only [t156074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185058_ok,t185059_ok,t185060_ok]
  decide +kernel
def t156073 : CertTree := (.conflictDup 4 6 8 11)
theorem t156073_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,9,0,10,5,3] [] [] t156073 = true := by
  decide +kernel
def t156072 : CertTree := (.conflictDup 0 4 8 11)
theorem t156072_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,9,0,10,5,3] [] [] t156072 = true := by
  decide +kernel
def t156071 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156071_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,0,10,5,3] [11] [] t156071 = true := by
  decide +kernel
def t156070 : CertTree := (.conflictDup 6 8 8 11)
theorem t156070_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,10,11,5,3] [] [] t156070 = true := by
  decide +kernel
def t156069 : CertTree := (.conflictDup 3 6 6 8)
theorem t156069_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,9,10,0,5,3] [] [] t156069 = true := by
  decide +kernel
def t156068 : CertTree := (.conflictDup 1 4 5 7)
theorem t156068_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,9,10,0,5,3] [] [] t156068 = true := by
  decide +kernel
def t156067 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t156067_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,10,0,5,3] [11] [] t156067 = true := by
  decide +kernel
def t156066 : CertTree := (.branch false t185054 [(2,t185055),(7,t185056),(8,t185057)])
theorem t156066_ok : checkTreeNode 12 85 12 [2,4,0,1,10,7,9,0,0,5,3] [] [] t156066 = true := by
  dsimp only [t156066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185054_ok,t185055_ok,t185056_ok,t185057_ok]
  decide +kernel
def t116236 : CertTree := (.branch false t156141 [(2,t156142),(4,t156143),(5,t156144)])
theorem t116236_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,9,10,7,5,3] [] [] t116236 = true := by
  dsimp only [t116236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156141_ok,t156142_ok,t156143_ok,t156144_ok]
  decide +kernel
def t116235 : CertTree := (.branch false t156137 [(2,t156138),(4,t156139),(7,t156140)])
theorem t116235_ok : checkTreeNode 12 85 11 [2,4,0,1,0,10,9,0,7,5,3] [] [] t116235 = true := by
  dsimp only [t116235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156137_ok,t156138_ok,t156139_ok,t156140_ok]
  decide +kernel
def t116234 : CertTree := (.dual 9 [(1,p 0x2e4a0e3c731439882c518828c2),(3,p 0x8420318c)] [])
theorem t116234_ok : checkTreeNode 12 85 11 [2,4,0,1,10,0,9,0,7,5,3] [] [] t116234 = true := by
  decide +kernel
def t116233 : CertTree := (.conflictDup 1 4 8 11)
theorem t116233_ok : checkTreeNode 12 85 11 [2,4,10,1,0,0,9,0,7,5,3] [] [] t116233 = true := by
  decide +kernel
def t116232 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116232_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,9,0,7,5,3] [10] [] t116232 = true := by
  decide +kernel
def t116231 : CertTree := (.branch false t156133 [(2,t156134),(4,t156135),(6,t156136)])
theorem t116231_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,0,10,7,5,3] [] [] t116231 = true := by
  dsimp only [t116231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156133_ok,t156134_ok,t156135_ok,t156136_ok]
  decide +kernel
def t116230 : CertTree := (.branch false t156129 [(2,t156130),(4,t156131),(7,t156132)])
theorem t116230_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,10,0,7,5,3] [] [] t116230 = true := by
  dsimp only [t116230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156129_ok,t156130_ok,t156131_ok,t156132_ok]
  decide +kernel
def t116229 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce),(1667,p 0x39ce)] [])
theorem t116229_ok : checkTreeNode 12 85 11 [2,4,0,1,10,9,0,0,7,5,3] [] [] t116229 = true := by
  decide +kernel
def t116228 : CertTree := (.conflictDup 1 4 8 11)
theorem t116228_ok : checkTreeNode 12 85 11 [2,4,10,1,0,9,0,0,7,5,3] [] [] t116228 = true := by
  decide +kernel
def t116227 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116227_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,0,0,7,5,3] [10] [] t116227 = true := by
  decide +kernel
def t116226 : CertTree := (.conflictDup 6 8 8 11)
theorem t116226_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,10,7,9,5,3] [] [] t116226 = true := by
  decide +kernel
def t116225 : CertTree := (.branch false t156125 [(2,t156126),(4,t156127),(6,t156128)])
theorem t116225_ok : checkTreeNode 12 85 11 [2,4,0,1,0,10,0,7,9,5,3] [] [] t116225 = true := by
  dsimp only [t116225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156125_ok,t156126_ok,t156127_ok,t156128_ok]
  decide +kernel
def t116224 : CertTree := (.dual 8 [(1,p 0x133c631431882c518820c2),(4,p 0x1e318c)] [])
theorem t116224_ok : checkTreeNode 12 85 11 [2,4,0,1,10,0,0,7,9,5,3] [] [] t116224 = true := by
  decide +kernel
def t116223 : CertTree := (.conflictDup 0 4 8 11)
theorem t116223_ok : checkTreeNode 12 85 11 [2,4,10,1,0,0,0,7,9,5,3] [] [] t116223 = true := by
  decide +kernel
def t116222 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t116222_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,0,7,9,5,3] [10] [] t116222 = true := by
  decide +kernel
def t116221 : CertTree := (.branch false t156121 [(2,t156122),(4,t156123),(5,t156124)])
theorem t116221_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,9,7,10,5,3] [] [] t116221 = true := by
  dsimp only [t116221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156121_ok,t156122_ok,t156123_ok,t156124_ok]
  decide +kernel
def t116220 : CertTree := (.branch false t156117 [(2,t156118),(4,t156119),(8,t156120)])
theorem t116220_ok : checkTreeNode 12 85 11 [2,4,0,1,0,10,9,7,0,5,3] [] [] t116220 = true := by
  dsimp only [t116220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156117_ok,t156118_ok,t156119_ok,t156120_ok]
  decide +kernel
def t116219 : CertTree := (.advance 3 5 t156116)
theorem t116219_ok : checkTreeNode 12 85 11 [2,4,0,1,10,0,9,7,0,5,3] [] [] t116219 = true := by
  dsimp only [t116219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156116_ok]
  decide +kernel
def t116218 : CertTree := (.conflictDup 0 3 6 8)
theorem t116218_ok : checkTreeNode 12 85 11 [2,4,10,1,0,0,9,7,0,5,3] [] [] t116218 = true := by
  decide +kernel
def t116217 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116217_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,9,7,0,5,3] [10] [] t116217 = true := by
  decide +kernel
def t116216 : CertTree := (.branch false t156112 [(2,t156113),(4,t156114),(6,t156115)])
theorem t116216_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,0,7,10,5,3] [] [] t116216 = true := by
  dsimp only [t116216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156112_ok,t156113_ok,t156114_ok,t156115_ok]
  decide +kernel
def t116215 : CertTree := (.branch false t156108 [(2,t156109),(4,t156110),(8,t156111)])
theorem t116215_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,10,7,0,5,3] [] [] t116215 = true := by
  dsimp only [t116215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156108_ok,t156109_ok,t156110_ok,t156111_ok]
  decide +kernel
def t116214 : CertTree := (.advance 3 5 t156107)
theorem t116214_ok : checkTreeNode 12 85 11 [2,4,0,1,10,9,0,7,0,5,3] [] [] t116214 = true := by
  dsimp only [t116214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156107_ok]
  decide +kernel
def t116213 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116213_ok : checkTreeNode 12 85 11 [2,4,10,1,0,9,0,7,0,5,3] [] [] t116213 = true := by
  decide +kernel
def t116212 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116212_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,0,7,0,5,3] [10] [] t116212 = true := by
  decide +kernel
def t116211 : CertTree := (.conflictDup 6 8 8 11)
theorem t116211_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,7,10,9,5,3] [] [] t116211 = true := by
  decide +kernel
def t116210 : CertTree := (.conflictDup 5 7 8 11)
theorem t116210_ok : checkTreeNode 12 85 11 [2,4,0,1,0,10,7,0,9,5,3] [] [] t116210 = true := by
  decide +kernel
def t116209 : CertTree := (.advance 3 5 t156106)
theorem t116209_ok : checkTreeNode 12 85 11 [2,4,0,1,10,0,7,0,9,5,3] [] [] t116209 = true := by
  dsimp only [t116209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156106_ok]
  decide +kernel
def t116208 : CertTree := (.conflictDup 0 4 8 11)
theorem t116208_ok : checkTreeNode 12 85 11 [2,4,10,1,0,0,7,0,9,5,3] [] [] t116208 = true := by
  decide +kernel
def t116207 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116207_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,7,0,9,5,3] [10] [] t116207 = true := by
  decide +kernel
def t116206 : CertTree := (.branch false t156102 [(2,t156103),(4,t156104),(5,t156105)])
theorem t116206_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,7,9,10,5,3] [] [] t116206 = true := by
  dsimp only [t116206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156102_ok,t156103_ok,t156104_ok,t156105_ok]
  decide +kernel
def t116205 : CertTree := (.branch false t156098 [(2,t156099),(4,t156100),(8,t156101)])
theorem t116205_ok : checkTreeNode 12 85 11 [2,4,0,1,0,10,7,9,0,5,3] [] [] t116205 = true := by
  dsimp only [t116205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156098_ok,t156099_ok,t156100_ok,t156101_ok]
  decide +kernel
def t116204 : CertTree := (.advance 3 5 t156097)
theorem t116204_ok : checkTreeNode 12 85 11 [2,4,0,1,10,0,7,9,0,5,3] [] [] t116204 = true := by
  dsimp only [t116204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156097_ok]
  decide +kernel
def t116203 : CertTree := (.conflictDup 0 3 6 8)
theorem t116203_ok : checkTreeNode 12 85 11 [2,4,10,1,0,0,7,9,0,5,3] [] [] t116203 = true := by
  decide +kernel
def t116202 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116202_ok : checkTreeNode 12 85 11 [2,4,0,1,0,0,7,9,0,5,3] [10] [] t116202 = true := by
  decide +kernel
def t116201 : CertTree := (.branch false t156093 [(2,t156094),(4,t156095),(7,t156096)])
theorem t116201_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,7,0,10,5,3] [] [] t116201 = true := by
  dsimp only [t116201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156093_ok,t156094_ok,t156095_ok,t156096_ok]
  decide +kernel
def t116200 : CertTree := (.branch false t156089 [(2,t156090),(4,t156091),(8,t156092)])
theorem t116200_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,7,10,0,5,3] [] [] t116200 = true := by
  dsimp only [t116200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156089_ok,t156090_ok,t156091_ok,t156092_ok]
  decide +kernel
def t116199 : CertTree := (.advance 3 5 t156088)
theorem t116199_ok : checkTreeNode 12 85 11 [2,4,0,1,10,9,7,0,0,5,3] [] [] t116199 = true := by
  dsimp only [t116199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156088_ok]
  decide +kernel
def t116198 : CertTree := (.conflictDup 0 3 5 7)
theorem t116198_ok : checkTreeNode 12 85 11 [2,4,10,1,0,9,7,0,0,5,3] [] [] t116198 = true := by
  decide +kernel
def t116197 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116197_ok : checkTreeNode 12 85 11 [2,4,0,1,0,9,7,0,0,5,3] [10] [] t116197 = true := by
  decide +kernel
def t116196 : CertTree := (.branch false t156084 [(2,t156085),(4,t156086),(6,t156087)])
theorem t116196_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,10,9,5,3] [] [] t116196 = true := by
  dsimp only [t116196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156084_ok,t156085_ok,t156086_ok,t156087_ok]
  decide +kernel
def t116195 : CertTree := (.conflictDup 5 7 8 11)
theorem t116195_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,0,9,5,3] [] [] t116195 = true := by
  decide +kernel
def t116194 : CertTree := (.conflictDup 4 6 8 11)
theorem t116194_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,0,9,5,3] [] [] t116194 = true := by
  decide +kernel
def t116193 : CertTree := (.conflictDup 0 4 8 11)
theorem t116193_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,0,9,5,3] [] [] t116193 = true := by
  decide +kernel
def t116192 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116192_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,0,9,5,3] [10] [] t116192 = true := by
  decide +kernel
def t116191 : CertTree := (.branch false t156080 [(2,t156081),(4,t156082),(6,t156083)])
theorem t116191_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,9,10,5,3] [] [] t116191 = true := by
  dsimp only [t116191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156080_ok,t156081_ok,t156082_ok,t156083_ok]
  decide +kernel
def t116190 : CertTree := (.branch false t156076 [(2,t156077),(4,t156078),(8,t156079)])
theorem t116190_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,9,0,5,3] [] [] t116190 = true := by
  dsimp only [t116190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156076_ok,t156077_ok,t156078_ok,t156079_ok]
  decide +kernel
def t116189 : CertTree := (.advance 3 5 t156075)
theorem t116189_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,9,0,5,3] [] [] t116189 = true := by
  dsimp only [t116189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156075_ok]
  decide +kernel
def t116188 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116188_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,9,0,5,3] [] [] t116188 = true := by
  decide +kernel
def t116187 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116187_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,9,0,5,3] [10] [] t116187 = true := by
  decide +kernel
def t116186 : CertTree := (.branch false t156071 [(2,t156072),(4,t156073),(7,t156074)])
theorem t116186_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,9,0,10,5,3] [] [] t116186 = true := by
  dsimp only [t116186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156071_ok,t156072_ok,t156073_ok,t156074_ok]
  decide +kernel
def t116185 : CertTree := (.branch false t156067 [(2,t156068),(4,t156069),(8,t156070)])
theorem t116185_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,9,10,0,5,3] [] [] t116185 = true := by
  dsimp only [t116185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156067_ok,t156068_ok,t156069_ok,t156070_ok]
  decide +kernel
def t116184 : CertTree := (.advance 3 5 t156066)
theorem t116184_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,9,0,0,5,3] [] [] t116184 = true := by
  dsimp only [t116184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156066_ok]
  decide +kernel
def t116183 : CertTree := (.conflictDup 0 3 5 7)
theorem t116183_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,9,0,0,5,3] [] [] t116183 = true := by
  decide +kernel
def t116182 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116182_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,9,0,0,5,3] [10] [] t116182 = true := by
  decide +kernel
def t77126 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t77126_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,0,9,7,5,3] [] [] t77126 = true := by
  decide +kernel
def t77125 : CertTree := (.branch false t116232 [(2,t116233),(4,t116234),(5,t116235),(7,t116236)])
theorem t77125_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,9,0,7,5,3] [] [] t77125 = true := by
  dsimp only [t77125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116232_ok,t116233_ok,t116234_ok,t116235_ok,t116236_ok]
  decide +kernel
def t77124 : CertTree := (.branch false t116227 [(2,t116228),(4,t116229),(6,t116230),(7,t116231)])
theorem t77124_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,0,0,7,5,3] [] [] t77124 = true := by
  dsimp only [t77124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116227_ok,t116228_ok,t116229_ok,t116230_ok,t116231_ok]
  decide +kernel
def t77123 : CertTree := (.dual 10000 [(3333,p 0x44f18c61218c4),(6667,p 0x89e318c)] [])
theorem t77123_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,0,0,7,5,3] [] [] t77123 = true := by
  decide +kernel
def t77122 : CertTree := (.conflictDup 0 3 8 11)
theorem t77122_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,0,0,7,5,3] [] [] t77122 = true := by
  decide +kernel
def t77121 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t77121_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,0,0,7,5,3] [9] [] t77121 = true := by
  decide +kernel
def t77120 : CertTree := (.branch false t116222 [(2,t116223),(4,t116224),(5,t116225),(6,t116226)])
theorem t77120_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,0,7,9,5,3] [] [] t77120 = true := by
  dsimp only [t77120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116222_ok,t116223_ok,t116224_ok,t116225_ok,t116226_ok]
  decide +kernel
def t77119 : CertTree := (.branch false t116217 [(2,t116218),(4,t116219),(5,t116220),(8,t116221)])
theorem t77119_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,9,7,0,5,3] [] [] t77119 = true := by
  dsimp only [t77119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116217_ok,t116218_ok,t116219_ok,t116220_ok,t116221_ok]
  decide +kernel
def t77118 : CertTree := (.branch false t116212 [(2,t116213),(4,t116214),(6,t116215),(8,t116216)])
theorem t77118_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,0,7,0,5,3] [] [] t77118 = true := by
  dsimp only [t77118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116212_ok,t116213_ok,t116214_ok,t116215_ok,t116216_ok]
  decide +kernel
def t77117 : CertTree := (.dual 9 [(1,p 0xb96941344731439882c518828c2),(2,p 0x25291e318c)] [])
theorem t77117_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,0,7,0,5,3] [] [] t77117 = true := by
  decide +kernel
def t77116 : CertTree := (.dual 4 [(1,p 0x172528226962948),(2,p 0x79a294a)] [])
theorem t77116_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,0,7,0,5,3] [] [] t77116 = true := by
  decide +kernel
def t77115 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t77115_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,0,7,0,5,3] [9] [] t77115 = true := by
  decide +kernel
def t77114 : CertTree := (.branch false t116207 [(2,t116208),(4,t116209),(5,t116210),(7,t116211)])
theorem t77114_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,7,0,9,5,3] [] [] t77114 = true := by
  dsimp only [t77114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116207_ok,t116208_ok,t116209_ok,t116210_ok,t116211_ok]
  decide +kernel
def t77113 : CertTree := (.branch false t116202 [(2,t116203),(4,t116204),(5,t116205),(8,t116206)])
theorem t77113_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,7,9,0,5,3] [] [] t77113 = true := by
  dsimp only [t77113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116202_ok,t116203_ok,t116204_ok,t116205_ok,t116206_ok]
  decide +kernel
def t77112 : CertTree := (.branch false t116197 [(2,t116198),(4,t116199),(7,t116200),(8,t116201)])
theorem t77112_ok : checkTreeNode 12 85 10 [2,4,0,1,0,9,7,0,0,5,3] [] [] t77112 = true := by
  dsimp only [t77112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116197_ok,t116198_ok,t116199_ok,t116200_ok,t116201_ok]
  decide +kernel
def t77111 : CertTree := (.dual 9 [(1,p 0xbae4a0e44731439882c518828c2),(2,p 0x4c8420318c)] [])
theorem t77111_ok : checkTreeNode 12 85 10 [2,4,0,1,9,0,7,0,0,5,3] [] [] t77111 = true := by
  decide +kernel
def t77110 : CertTree := (.dual 10000 [(64,p 0xbae4a0e44f18a40c51852882942),(1019,p 0x2eb9283913c62902946),(63,p 0x2e99283913c62902946),(128,p 0x174c841c89e2948),(382,p 0x1744841c79a2948),(446,p 0x1321081a314a),(382,p 0x21081a294a)] [])
theorem t77110_ok : checkTreeNode 12 85 10 [2,4,9,1,0,0,7,0,0,5,3] [] [] t77110 = true := by
  decide +kernel
def t77109 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t77109_ok : checkTreeNode 12 85 10 [2,4,0,1,0,0,7,0,0,5,3] [9] [] t77109 = true := by
  decide +kernel
def t77108 : CertTree := (.branch false t116192 [(2,t116193),(4,t116194),(6,t116195),(7,t116196)])
theorem t77108_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,0,9,5,3] [] [] t77108 = true := by
  dsimp only [t77108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116192_ok,t116193_ok,t116194_ok,t116195_ok,t116196_ok]
  decide +kernel
def t77107 : CertTree := (.branch false t116187 [(2,t116188),(4,t116189),(6,t116190),(8,t116191)])
theorem t77107_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,9,0,5,3] [] [] t77107 = true := by
  dsimp only [t77107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116187_ok,t116188_ok,t116189_ok,t116190_ok,t116191_ok]
  decide +kernel
def t77106 : CertTree := (.branch false t116182 [(2,t116183),(4,t116184),(7,t116185),(8,t116186)])
theorem t77106_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,9,0,0,5,3] [] [] t77106 = true := by
  dsimp only [t77106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116182_ok,t116183_ok,t116184_ok,t116185_ok,t116186_ok]
  decide +kernel
def t77105 : CertTree := (.dual 10 [(1,p 0xbae990730739439c834518828c2),(3,p 0x9a239ce)] [])
theorem t77105_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,0,0,0,5,3] [] [] t77105 = true := by
  decide +kernel
def t77104 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t77104_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,0,0,0,5,3] [] [] t77104 = true := by
  decide +kernel
def t77103 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t77103_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,0,0,5,3] [9] [] t77103 = true := by
  decide +kernel
def t41701 : CertTree := (.branch false t77121 [(2,t77122),(4,t77123),(5,t77124),(6,t77125),(7,t77126)])
theorem t41701_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,0,0,7,5,3] [] [] t41701 = true := by
  dsimp only [t41701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77121_ok,t77122_ok,t77123_ok,t77124_ok,t77125_ok,t77126_ok]
  decide +kernel
def t41700 : CertTree := (.branch false t77115 [(2,t77116),(4,t77117),(5,t77118),(6,t77119),(8,t77120)])
theorem t41700_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,0,7,0,5,3] [] [] t41700 = true := by
  dsimp only [t41700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77115_ok,t77116_ok,t77117_ok,t77118_ok,t77119_ok,t77120_ok]
  decide +kernel
def t41699 : CertTree := (.branch false t77109 [(2,t77110),(4,t77111),(5,t77112),(7,t77113),(8,t77114)])
theorem t41699_ok : checkTreeNode 12 85 9 [2,4,0,1,0,0,7,0,0,5,3] [] [] t41699 = true := by
  dsimp only [t41699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77109_ok,t77110_ok,t77111_ok,t77112_ok,t77113_ok,t77114_ok]
  decide +kernel
def t41698 : CertTree := (.branch false t77103 [(2,t77104),(4,t77105),(6,t77106),(7,t77107),(8,t77108)])
theorem t41698_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,0,0,5,3] [] [] t41698 = true := by
  dsimp only [t41698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77103_ok,t77104_ok,t77105_ok,t77106_ok,t77107_ok,t77108_ok]
  decide +kernel
def t20612 : CertTree := (.advance 9 11 t41701)
theorem t20612_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,0,7,5,3] [] [] t20612 = true := by
  dsimp only [t20612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41701_ok]
  decide +kernel
def t20611 : CertTree := (.advance 9 11 t41700)
theorem t20611_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,7,0,5,3] [] [] t20611 = true := by
  dsimp only [t20611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41700_ok]
  decide +kernel
def t20610 : CertTree := (.advance 9 11 t41699)
theorem t20610_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,7,0,0,5,3] [] [] t20610 = true := by
  dsimp only [t20610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41699_ok]
  decide +kernel
def t20609 : CertTree := (.advance 9 11 t41698)
theorem t20609_ok : checkTreeNode 12 85 8 [2,4,0,1,0,7,0,0,0,5,3] [] [] t20609 = true := by
  dsimp only [t20609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41698_ok]
  decide +kernel
def t20608 : CertTree := (.conflictDup 3 5 9 11)
theorem t20608_ok : checkTreeNode 12 85 8 [2,4,0,1,7,0,0,0,0,5,3] [] [] t20608 = true := by
  decide +kernel
def t20607 : CertTree := (.conflictDup 2 4 9 11)
theorem t20607_ok : checkTreeNode 12 85 8 [2,4,7,1,0,0,0,0,0,5,3] [] [] t20607 = true := by
  decide +kernel
def t20606 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20606_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,0,0,5,3] [7] [] t20606 = true := by
  decide +kernel
def t9554 : CertTree := (.branch false t20606 [(2,t20607),(4,t20608),(5,t20609),(6,t20610),(7,t20611),(8,t20612)])
theorem t9554_ok : checkTreeNode 12 85 7 [2,4,0,1,0,0,0,0,0,5,3] [] [] t9554 = true := by
  dsimp only [t9554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20606_ok,t20607_ok,t20608_ok,t20609_ok,t20610_ok,t20611_ok,t20612_ok]
  decide +kernel
def t3844 : CertTree := (.dual 10 [(1,p 0x2ebaa89062873106962882),(1,p 0x1544f18c60a1082)] [])
theorem t3844_ok : checkTreeNode 12 85 6 [2,0,0,1,5,0,0,0,0,4,3] [] [] t3844 = true := by
  decide +kernel
def t3843 : CertTree := (.dual 9999 [(312,p 0x2ebaa89e394818a3162882),(626,p 0x2eba689e314814a3122082),(624,p 0x2eaa289a314814a3122082),(625,p 0x1e318c),(626,p 0x39ce)] [])
theorem t3843_ok : checkTreeNode 12 85 6 [2,0,5,1,0,0,0,0,0,4,3] [] [] t3843 = true := by
  decide +kernel
def t3842 : CertTree := (.conflictDup 0 2 9 11)
theorem t3842_ok : checkTreeNode 12 85 6 [2,5,0,1,0,0,0,0,0,4,3] [] [] t3842 = true := by
  decide +kernel
def t3841 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t3841_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,0,0,4,3] [5] [] t3841 = true := by
  decide +kernel
def t3808 : CertTree := (.advance 0 2 t9554)
theorem t3808_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,0,0,5,3] [] [] t3808 = true := by
  dsimp only [t3808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9554_ok]
  decide +kernel
end Pure12L85
