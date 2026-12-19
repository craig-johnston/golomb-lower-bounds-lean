import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211115 : CertTree := (.conflictDup 1 3 7 10)
theorem t211115_ok : checkTreeNode 12 85 18 [2,6,17,1,13,5,10,11,9,3,4] [] [] t211115 = true := by
  decide +kernel
def t211114 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211114_ok : checkTreeNode 12 85 18 [2,6,0,1,13,5,10,11,9,3,4] [17] [] t211114 = true := by
  decide +kernel
def t210886 : CertTree := (.branch false t211114 [(2,t211115)])
theorem t210886_ok : checkTreeNode 12 85 17 [2,6,0,1,13,5,10,11,9,3,4] [] [] t210886 = true := by
  dsimp only [t210886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211114_ok,t211115_ok]
  decide +kernel
def t210148 : CertTree := (.conflictDup 4 7 7 9)
theorem t210148_ok : checkTreeNode 12 85 16 [2,6,0,1,11,9,5,15,10,3,4] [] [] t210148 = true := by
  decide +kernel
def t210147 : CertTree := (.conflictDup 1 3 3 6)
theorem t210147_ok : checkTreeNode 12 85 16 [2,6,15,1,11,9,5,0,10,3,4] [] [] t210147 = true := by
  decide +kernel
def t210146 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210146_ok : checkTreeNode 12 85 16 [2,6,0,1,11,9,5,0,10,3,4] [15] [] t210146 = true := by
  decide +kernel
def t210145 : CertTree := (.advance 8 11 t210886)
theorem t210145_ok : checkTreeNode 12 85 16 [2,6,0,1,13,5,10,11,9,3,4] [] [] t210145 = true := by
  dsimp only [t210145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210886_ok]
  decide +kernel
def t207763 : CertTree := (.branch false t210146 [(2,t210147),(7,t210148)])
theorem t207763_ok : checkTreeNode 12 85 15 [2,6,0,1,11,9,5,0,10,3,4] [] [] t207763 = true := by
  dsimp only [t207763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210146_ok,t210147_ok,t210148_ok]
  decide +kernel
def t207762 : CertTree := (.advance 5 7 t210145)
theorem t207762_ok : checkTreeNode 12 85 15 [2,6,0,1,13,5,10,11,9,3,4] [] [] t207762 = true := by
  dsimp only [t207762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210145_ok]
  decide +kernel
def t200951 : CertTree := (.advance 5 7 t207763)
theorem t200951_ok : checkTreeNode 12 85 14 [2,6,0,1,11,9,5,0,10,3,4] [] [] t200951 = true := by
  dsimp only [t200951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207763_ok]
  decide +kernel
def t200950 : CertTree := (.advance 3 5 t207762)
theorem t200950_ok : checkTreeNode 12 85 14 [2,6,0,1,13,5,10,11,9,3,4] [] [] t200950 = true := by
  dsimp only [t200950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207762_ok]
  decide +kernel
def t200949 : CertTree := (.conflictDup 1 4 7 9)
theorem t200949_ok : checkTreeNode 12 85 14 [2,6,13,1,0,5,10,11,9,3,4] [] [] t200949 = true := by
  decide +kernel
def t200948 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200948_ok : checkTreeNode 12 85 14 [2,6,0,1,0,5,10,11,9,3,4] [13] [] t200948 = true := by
  decide +kernel
def t185038 : CertTree := (.advance 8 10 t200951)
theorem t185038_ok : checkTreeNode 12 85 13 [2,6,0,1,11,9,5,0,10,3,4] [] [] t185038 = true := by
  dsimp only [t185038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200951_ok]
  decide +kernel
def t185037 : CertTree := (.conflictDup 4 6 8 11)
theorem t185037_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,5,0,12,3,4] [] [] t185037 = true := by
  decide +kernel
def t185036 : CertTree := (.dual 10000 [(81,p 0xb96940b49c4a4c34618830c2),(651,p 0xb96940b49c4a4c34518828c2),(81,p 0x5cb4a04a4e34518828c2),(163,p 0x5cb4a04a4e2c418820c2),(81,p 0x2e52502c418820c2),(163,p 0x5a52)] [])
theorem t185036_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,5,12,0,3,4] [] [] t185036 = true := by
  decide +kernel
def t185035 : CertTree := (.conflictDup 1 4 4 6)
theorem t185035_ok : checkTreeNode 12 85 13 [2,6,12,1,10,9,5,0,0,3,4] [] [] t185035 = true := by
  decide +kernel
def t185034 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t185034_ok : checkTreeNode 12 85 13 [2,6,0,1,10,9,5,0,0,3,4] [12] [] t185034 = true := by
  decide +kernel
def t185033 : CertTree := (.branch false t200948 [(2,t200949),(4,t200950)])
theorem t185033_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,10,11,9,3,4] [] [] t185033 = true := by
  dsimp only [t185033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200948_ok,t200949_ok,t200950_ok]
  decide +kernel
def t185032 : CertTree := (.conflictDup 4 6 8 11)
theorem t185032_ok : checkTreeNode 12 85 13 [2,6,0,1,12,5,11,9,10,3,4] [] [] t185032 = true := by
  decide +kernel
def t185031 : CertTree := (.conflictDup 2 4 8 10)
theorem t185031_ok : checkTreeNode 12 85 13 [2,6,12,1,0,5,11,9,10,3,4] [] [] t185031 = true := by
  decide +kernel
def t185030 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185030_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,11,9,10,3,4] [12] [] t185030 = true := by
  decide +kernel
def t185029 : CertTree := (.conflictDup 3 6 8 11)
theorem t185029_ok : checkTreeNode 12 85 13 [2,6,0,1,12,5,10,9,11,3,4] [] [] t185029 = true := by
  decide +kernel
def t185028 : CertTree := (.conflictDup 1 3 8 11)
theorem t185028_ok : checkTreeNode 12 85 13 [2,6,12,1,0,5,10,9,11,3,4] [] [] t185028 = true := by
  decide +kernel
def t185027 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185027_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,10,9,11,3,4] [12] [] t185027 = true := by
  decide +kernel
def t185026 : CertTree := (.conflictDup 4 6 8 11)
theorem t185026_ok : checkTreeNode 12 85 13 [2,6,0,1,12,5,9,11,10,3,4] [] [] t185026 = true := by
  decide +kernel
def t185025 : CertTree := (.conflictDup 2 4 8 10)
theorem t185025_ok : checkTreeNode 12 85 13 [2,6,12,1,0,5,9,11,10,3,4] [] [] t185025 = true := by
  decide +kernel
def t185024 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185024_ok : checkTreeNode 12 85 13 [2,6,0,1,0,5,9,11,10,3,4] [12] [] t185024 = true := by
  decide +kernel
def t156004 : CertTree := (.conflictDup 6 8 8 11)
theorem t156004_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,11,9,3,4] [] [] t156004 = true := by
  decide +kernel
def t156003 : CertTree := (.conflictDup 3 5 8 10)
theorem t156003_ok : checkTreeNode 12 85 12 [2,6,0,1,11,10,5,0,9,3,4] [] [] t156003 = true := by
  decide +kernel
def t156002 : CertTree := (.conflictDup 2 4 8 10)
theorem t156002_ok : checkTreeNode 12 85 12 [2,6,11,1,0,10,5,0,9,3,4] [] [] t156002 = true := by
  decide +kernel
def t156001 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t156001_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,0,9,3,4] [11] [] t156001 = true := by
  decide +kernel
def t156000 : CertTree := (.conflictDup 6 8 8 10)
theorem t156000_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,9,11,3,4] [] [] t156000 = true := by
  decide +kernel
def t155999 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t155999_ok : checkTreeNode 12 85 12 [2,6,0,1,11,10,5,9,0,3,4] [] [] t155999 = true := by
  decide +kernel
def t155998 : CertTree := (.dual 2 [(1,p 0x2929162948)] [])
theorem t155998_ok : checkTreeNode 12 85 12 [2,6,11,1,0,10,5,9,0,3,4] [] [] t155998 = true := by
  decide +kernel
def t155997 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155997_ok : checkTreeNode 12 85 12 [2,6,0,1,0,10,5,9,0,3,4] [11] [] t155997 = true := by
  decide +kernel
def t155996 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t155996_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,5,11,10,3,4] [] [] t155996 = true := by
  decide +kernel
def t155995 : CertTree := (.advance 3 5 t185038)
theorem t155995_ok : checkTreeNode 12 85 12 [2,6,0,1,11,9,5,0,10,3,4] [] [] t155995 = true := by
  dsimp only [t155995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185038_ok]
  decide +kernel
def t155994 : CertTree := (.conflictDup 1 3 8 11)
theorem t155994_ok : checkTreeNode 12 85 12 [2,6,11,1,0,9,5,0,10,3,4] [] [] t155994 = true := by
  decide +kernel
def t155993 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155993_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,5,0,10,3,4] [11] [] t155993 = true := by
  decide +kernel
def t155992 : CertTree := (.conflictDup 5 7 8 10)
theorem t155992_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,5,10,11,3,4] [] [] t155992 = true := by
  decide +kernel
def t155991 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t155991_ok : checkTreeNode 12 85 12 [2,6,0,1,11,9,5,10,0,3,4] [] [] t155991 = true := by
  decide +kernel
def t155990 : CertTree := (.dual 3 [(1,p 0x2d291a2948)] [])
theorem t155990_ok : checkTreeNode 12 85 12 [2,6,11,1,0,9,5,10,0,3,4] [] [] t155990 = true := by
  decide +kernel
def t155989 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155989_ok : checkTreeNode 12 85 12 [2,6,0,1,0,9,5,10,0,3,4] [11] [] t155989 = true := by
  decide +kernel
def t155988 : CertTree := (.branch false t185034 [(2,t185035),(7,t185036),(8,t185037)])
theorem t155988_ok : checkTreeNode 12 85 12 [2,6,0,1,10,9,5,0,0,3,4] [] [] t155988 = true := by
  dsimp only [t155988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185034_ok,t185035_ok,t185036_ok,t185037_ok]
  decide +kernel
def t155987 : CertTree := (.conflictDup 5 7 8 11)
theorem t155987_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,11,10,9,3,4] [] [] t155987 = true := by
  decide +kernel
def t155986 : CertTree := (.conflictDup 4 6 8 11)
theorem t155986_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,0,10,9,3,4] [] [] t155986 = true := by
  decide +kernel
def t155985 : CertTree := (.conflictDup 2 4 8 10)
theorem t155985_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,0,10,9,3,4] [] [] t155985 = true := by
  decide +kernel
def t155984 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t155984_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,0,10,9,3,4] [11] [] t155984 = true := by
  decide +kernel
def t155983 : CertTree := (.advance 8 10 t185033)
theorem t155983_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,11,9,3,4] [] [] t155983 = true := by
  dsimp only [t155983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185033_ok]
  decide +kernel
def t155982 : CertTree := (.conflictDup 4 6 8 11)
theorem t155982_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,10,0,9,3,4] [] [] t155982 = true := by
  decide +kernel
def t155981 : CertTree := (.conflictDup 2 4 8 10)
theorem t155981_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,10,0,9,3,4] [] [] t155981 = true := by
  decide +kernel
def t155980 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155980_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,0,9,3,4] [11] [] t155980 = true := by
  decide +kernel
def t155979 : CertTree := (.branch false t185030 [(2,t185031),(4,t185032)])
theorem t155979_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,11,9,10,3,4] [] [] t155979 = true := by
  dsimp only [t155979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185030_ok,t185031_ok,t185032_ok]
  decide +kernel
def t155978 : CertTree := (.conflictDup 3 6 8 11)
theorem t155978_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,0,9,10,3,4] [] [] t155978 = true := by
  decide +kernel
def t155977 : CertTree := (.conflictDup 1 3 8 11)
theorem t155977_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,0,9,10,3,4] [] [] t155977 = true := by
  decide +kernel
def t155976 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t155976_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,0,9,10,3,4] [11] [] t155976 = true := by
  decide +kernel
def t155975 : CertTree := (.branch false t185027 [(2,t185028),(4,t185029)])
theorem t155975_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,9,11,3,4] [] [] t155975 = true := by
  dsimp only [t155975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185027_ok,t185028_ok,t185029_ok]
  decide +kernel
def t155974 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155974_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,10,9,0,3,4] [] [] t155974 = true := by
  decide +kernel
def t155973 : CertTree := (.conflictDup 0 3 6 8)
theorem t155973_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,10,9,0,3,4] [] [] t155973 = true := by
  decide +kernel
def t155972 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155972_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,10,9,0,3,4] [11] [] t155972 = true := by
  decide +kernel
def t155971 : CertTree := (.branch false t185024 [(2,t185025),(4,t185026)])
theorem t155971_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,9,11,10,3,4] [] [] t155971 = true := by
  dsimp only [t155971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185024_ok,t185025_ok,t185026_ok]
  decide +kernel
def t155970 : CertTree := (.conflictDup 3 6 8 11)
theorem t155970_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,9,0,10,3,4] [] [] t155970 = true := by
  decide +kernel
def t155969 : CertTree := (.conflictDup 1 3 8 11)
theorem t155969_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,9,0,10,3,4] [] [] t155969 = true := by
  decide +kernel
def t155968 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155968_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,9,0,10,3,4] [11] [] t155968 = true := by
  decide +kernel
def t155967 : CertTree := (.conflictDup 5 7 8 10)
theorem t155967_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,9,10,11,3,4] [] [] t155967 = true := by
  decide +kernel
def t155966 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t155966_ok : checkTreeNode 12 85 12 [2,6,0,1,11,5,9,10,0,3,4] [] [] t155966 = true := by
  decide +kernel
def t155965 : CertTree := (.conflictDup 0 3 6 8)
theorem t155965_ok : checkTreeNode 12 85 12 [2,6,11,1,0,5,9,10,0,3,4] [] [] t155965 = true := by
  decide +kernel
def t155964 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155964_ok : checkTreeNode 12 85 12 [2,6,0,1,0,5,9,10,0,3,4] [11] [] t155964 = true := by
  decide +kernel
def t155963 : CertTree := (.conflictDup 5 7 8 11)
theorem t155963_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,11,9,10,3,5] [] [] t155963 = true := by
  decide +kernel
def t155962 : CertTree := (.conflictDup 4 6 8 11)
theorem t155962_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,0,9,10,3,5] [] [] t155962 = true := by
  decide +kernel
def t155961 : CertTree := (.conflictDup 0 4 8 11)
theorem t155961_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,0,9,10,3,5] [] [] t155961 = true := by
  decide +kernel
def t155960 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t155960_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,0,9,10,3,5] [11] [] t155960 = true := by
  decide +kernel
def t155959 : CertTree := (.conflictDup 6 8 8 11)
theorem t155959_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,10,9,11,3,5] [] [] t155959 = true := by
  decide +kernel
def t155958 : CertTree := (.conflictDup 3 6 6 8)
theorem t155958_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,10,9,0,3,5] [] [] t155958 = true := by
  decide +kernel
def t155957 : CertTree := (.conflictDup 0 3 5 7)
theorem t155957_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,10,9,0,3,5] [] [] t155957 = true := by
  decide +kernel
def t155956 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155956_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,10,9,0,3,5] [11] [] t155956 = true := by
  decide +kernel
def t155955 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t155955_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,11,10,3,5] [] [] t155955 = true := by
  decide +kernel
def t155954 : CertTree := (.conflictDup 4 6 8 11)
theorem t155954_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,9,0,10,3,5] [] [] t155954 = true := by
  decide +kernel
def t155953 : CertTree := (.conflictDup 0 4 8 11)
theorem t155953_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,9,0,10,3,5] [] [] t155953 = true := by
  decide +kernel
def t155952 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155952_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,0,10,3,5] [11] [] t155952 = true := by
  decide +kernel
def t155951 : CertTree := (.conflictDup 6 8 8 11)
theorem t155951_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,10,11,3,5] [] [] t155951 = true := by
  decide +kernel
def t155950 : CertTree := (.conflictDup 3 6 6 8)
theorem t155950_ok : checkTreeNode 12 85 12 [2,4,0,1,11,7,9,10,0,3,5] [] [] t155950 = true := by
  decide +kernel
def t155949 : CertTree := (.conflictDup 1 4 5 7)
theorem t155949_ok : checkTreeNode 12 85 12 [2,4,11,1,0,7,9,10,0,3,5] [] [] t155949 = true := by
  decide +kernel
def t155948 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155948_ok : checkTreeNode 12 85 12 [2,4,0,1,0,7,9,10,0,3,5] [11] [] t155948 = true := by
  decide +kernel
def t116094 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t116094_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,10,9,3,4] [] [] t116094 = true := by
  decide +kernel
def t116093 : CertTree := (.branch false t156001 [(2,t156002),(4,t156003),(7,t156004)])
theorem t116093_ok : checkTreeNode 12 85 11 [2,6,0,1,0,10,5,0,9,3,4] [] [] t116093 = true := by
  dsimp only [t116093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156001_ok,t156002_ok,t156003_ok,t156004_ok]
  decide +kernel
def t116092 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44831439882c518828c2),(555,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] [])
theorem t116092_ok : checkTreeNode 12 85 11 [2,6,0,1,10,0,5,0,9,3,4] [] [] t116092 = true := by
  decide +kernel
def t116091 : CertTree := (.conflictDup 1 3 8 11)
theorem t116091_ok : checkTreeNode 12 85 11 [2,6,10,1,0,0,5,0,9,3,4] [] [] t116091 = true := by
  decide +kernel
def t116090 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t116090_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,0,9,3,4] [10] [] t116090 = true := by
  decide +kernel
def t116089 : CertTree := (.dual 10004 [(146,p 0xba241483c718830c2),(631,p 0x89e39482c518820c2),(485,p 0x89e314824418820c2),(49,p 0x7962948),(48,p 0x6962948),(49,p 0x318c)] [])
theorem t116089_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,9,10,3,4] [] [] t116089 = true := by
  decide +kernel
def t116088 : CertTree := (.branch false t155997 [(2,t155998),(4,t155999),(8,t156000)])
theorem t116088_ok : checkTreeNode 12 85 11 [2,6,0,1,0,10,5,9,0,3,4] [] [] t116088 = true := by
  dsimp only [t116088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155997_ok,t155998_ok,t155999_ok,t156000_ok]
  decide +kernel
def t116087 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t116087_ok : checkTreeNode 12 85 11 [2,6,0,1,10,0,5,9,0,3,4] [] [] t116087 = true := by
  decide +kernel
def t116086 : CertTree := (.dual 8 [(1,p 0x2e5a5029272278e520528c2944),(1,p 0x318c)] [])
theorem t116086_ok : checkTreeNode 12 85 11 [2,6,10,1,0,0,5,9,0,3,4] [] [] t116086 = true := by
  decide +kernel
def t116085 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116085_ok : checkTreeNode 12 85 11 [2,6,0,1,0,0,5,9,0,3,4] [10] [] t116085 = true := by
  decide +kernel
def t116084 : CertTree := (.branch false t155993 [(2,t155994),(4,t155995),(7,t155996)])
theorem t116084_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,5,0,10,3,4] [] [] t116084 = true := by
  dsimp only [t116084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155993_ok,t155994_ok,t155995_ok,t155996_ok]
  decide +kernel
def t116083 : CertTree := (.branch false t155989 [(2,t155990),(4,t155991),(8,t155992)])
theorem t116083_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,5,10,0,3,4] [] [] t116083 = true := by
  dsimp only [t116083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155989_ok,t155990_ok,t155991_ok,t155992_ok]
  decide +kernel
def t116082 : CertTree := (.advance 3 5 t155988)
theorem t116082_ok : checkTreeNode 12 85 11 [2,6,0,1,10,9,5,0,0,3,4] [] [] t116082 = true := by
  dsimp only [t116082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155988_ok]
  decide +kernel
def t116081 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t116081_ok : checkTreeNode 12 85 11 [2,6,10,1,0,9,5,0,0,3,4] [] [] t116081 = true := by
  decide +kernel
def t116080 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116080_ok : checkTreeNode 12 85 11 [2,6,0,1,0,9,5,0,0,3,4] [10] [] t116080 = true := by
  decide +kernel
def t116079 : CertTree := (.branch false t155984 [(2,t155985),(4,t155986),(6,t155987)])
theorem t116079_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,10,9,3,4] [] [] t116079 = true := by
  dsimp only [t116079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155984_ok,t155985_ok,t155986_ok,t155987_ok]
  decide +kernel
def t116078 : CertTree := (.branch false t155980 [(2,t155981),(4,t155982),(7,t155983)])
theorem t116078_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,10,0,9,3,4] [] [] t116078 = true := by
  dsimp only [t116078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155980_ok,t155981_ok,t155982_ok,t155983_ok]
  decide +kernel
def t116077 : CertTree := (.conflictDup 3 6 8 11)
theorem t116077_ok : checkTreeNode 12 85 11 [2,6,0,1,10,5,0,0,9,3,4] [] [] t116077 = true := by
  decide +kernel
def t116076 : CertTree := (.conflictDup 1 3 8 11)
theorem t116076_ok : checkTreeNode 12 85 11 [2,6,10,1,0,5,0,0,9,3,4] [] [] t116076 = true := by
  decide +kernel
def t116075 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116075_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,0,9,3,4] [10] [] t116075 = true := by
  decide +kernel
def t116074 : CertTree := (.branch false t155976 [(2,t155977),(4,t155978),(6,t155979)])
theorem t116074_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,9,10,3,4] [] [] t116074 = true := by
  dsimp only [t116074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155976_ok,t155977_ok,t155978_ok,t155979_ok]
  decide +kernel
def t116073 : CertTree := (.branch false t155972 [(2,t155973),(4,t155974),(8,t155975)])
theorem t116073_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,10,9,0,3,4] [] [] t116073 = true := by
  dsimp only [t116073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155972_ok,t155973_ok,t155974_ok,t155975_ok]
  decide +kernel
def t116072 : CertTree := (.dual 10001 [(526,p 0x5cb4a0b94730839441c834618830c2),(527,p 0x5cb4a0890730739439c82c418820c2),(1052,p 0x4a52)] [])
theorem t116072_ok : checkTreeNode 12 85 11 [2,6,0,1,10,5,0,9,0,3,4] [] [] t116072 = true := by
  decide +kernel
def t116071 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839868c520528c2944),(3333,p 0x39ce)] [])
theorem t116071_ok : checkTreeNode 12 85 11 [2,6,10,1,0,5,0,9,0,3,4] [] [] t116071 = true := by
  decide +kernel
def t116070 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116070_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,0,9,0,3,4] [10] [] t116070 = true := by
  decide +kernel
def t116069 : CertTree := (.branch false t155968 [(2,t155969),(4,t155970),(7,t155971)])
theorem t116069_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,9,0,10,3,4] [] [] t116069 = true := by
  dsimp only [t116069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155968_ok,t155969_ok,t155970_ok,t155971_ok]
  decide +kernel
def t116068 : CertTree := (.branch false t155964 [(2,t155965),(4,t155966),(8,t155967)])
theorem t116068_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,9,10,0,3,4] [] [] t116068 = true := by
  dsimp only [t116068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155964_ok,t155965_ok,t155966_ok,t155967_ok]
  decide +kernel
def t116067 : CertTree := (.dual 20 [(1,p 0x5d72d0714830841442083c618830c2),(1,p 0x1754841c420c2c418820c2),(2,p 0x2a4210)] [])
theorem t116067_ok : checkTreeNode 12 85 11 [2,6,0,1,10,5,9,0,0,3,4] [] [] t116067 = true := by
  decide +kernel
def t116066 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t116066_ok : checkTreeNode 12 85 11 [2,6,10,1,0,5,9,0,0,3,4] [] [] t116066 = true := by
  decide +kernel
def t116065 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116065_ok : checkTreeNode 12 85 11 [2,6,0,1,0,5,9,0,0,3,4] [10] [] t116065 = true := by
  decide +kernel
def t116064 : CertTree := (.dual 20 [(2,p 0x1520e61e39482c418820c2),(1,p 0x111ce61a314824418820c2),(1,p 0x1ce7162948)] [])
theorem t116064_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,10,9,3,5] [] [] t116064 = true := by
  decide +kernel
def t116063 : CertTree := (.conflictDup 5 7 8 11)
theorem t116063_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,0,9,3,5] [] [] t116063 = true := by
  decide +kernel
def t116062 : CertTree := (.conflictDup 4 6 8 11)
theorem t116062_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,0,9,3,5] [] [] t116062 = true := by
  decide +kernel
def t116061 : CertTree := (.conflictDup 0 4 8 11)
theorem t116061_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,0,9,3,5] [] [] t116061 = true := by
  decide +kernel
def t116060 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t116060_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,0,9,3,5] [10] [] t116060 = true := by
  decide +kernel
def t116059 : CertTree := (.branch false t155960 [(2,t155961),(4,t155962),(6,t155963)])
theorem t116059_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,9,10,3,5] [] [] t116059 = true := by
  dsimp only [t116059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155960_ok,t155961_ok,t155962_ok,t155963_ok]
  decide +kernel
def t116058 : CertTree := (.branch false t155956 [(2,t155957),(4,t155958),(8,t155959)])
theorem t116058_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,10,9,0,3,5] [] [] t116058 = true := by
  dsimp only [t116058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155956_ok,t155957_ok,t155958_ok,t155959_ok]
  decide +kernel
def t116057 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730739439c82c518820c2),(1,p 0x94a439ce)] [])
theorem t116057_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,0,9,0,3,5] [] [] t116057 = true := by
  decide +kernel
def t116056 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t116056_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,0,9,0,3,5] [] [] t116056 = true := by
  decide +kernel
def t116055 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t116055_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,0,9,0,3,5] [10] [] t116055 = true := by
  decide +kernel
def t116054 : CertTree := (.branch false t155952 [(2,t155953),(4,t155954),(7,t155955)])
theorem t116054_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,9,0,10,3,5] [] [] t116054 = true := by
  dsimp only [t116054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155952_ok,t155953_ok,t155954_ok,t155955_ok]
  decide +kernel
def t116053 : CertTree := (.branch false t155948 [(2,t155949),(4,t155950),(8,t155951)])
theorem t116053_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,9,10,0,3,5] [] [] t116053 = true := by
  dsimp only [t116053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155948_ok,t155949_ok,t155950_ok,t155951_ok]
  decide +kernel
def t116052 : CertTree := (.dual 8 [(1,p 0x175c941c420c2c518820c2),(1,p 0x264210)] [])
theorem t116052_ok : checkTreeNode 12 85 11 [2,4,0,1,10,7,9,0,0,3,5] [] [] t116052 = true := by
  decide +kernel
def t116051 : CertTree := (.conflictDup 0 3 5 7)
theorem t116051_ok : checkTreeNode 12 85 11 [2,4,10,1,0,7,9,0,0,3,5] [] [] t116051 = true := by
  decide +kernel
def t116050 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t116050_ok : checkTreeNode 12 85 11 [2,4,0,1,0,7,9,0,0,3,5] [10] [] t116050 = true := by
  decide +kernel
def t76977 : CertTree := (.branch false t116090 [(2,t116091),(4,t116092),(5,t116093),(7,t116094)])
theorem t76977_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,0,9,3,4] [] [] t76977 = true := by
  dsimp only [t76977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116090_ok,t116091_ok,t116092_ok,t116093_ok,t116094_ok]
  decide +kernel
def t76976 : CertTree := (.branch false t116085 [(2,t116086),(4,t116087),(5,t116088),(8,t116089)])
theorem t76976_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,9,0,3,4] [] [] t76976 = true := by
  dsimp only [t76976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116085_ok,t116086_ok,t116087_ok,t116088_ok,t116089_ok]
  decide +kernel
def t76975 : CertTree := (.branch false t116080 [(2,t116081),(4,t116082),(7,t116083),(8,t116084)])
theorem t76975_ok : checkTreeNode 12 85 10 [2,6,0,1,0,9,5,0,0,3,4] [] [] t76975 = true := by
  dsimp only [t76975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116080_ok,t116081_ok,t116082_ok,t116083_ok,t116084_ok]
  decide +kernel
def t76974 : CertTree := (.dual 8 [(1,p 0xbae520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t76974_ok : checkTreeNode 12 85 10 [2,6,0,1,9,0,5,0,0,3,4] [] [] t76974 = true := by
  decide +kernel
def t76973 : CertTree := (.dual 8 [(1,p 0x5d729072278e520528c2944),(1,p 0x318c)] [])
theorem t76973_ok : checkTreeNode 12 85 10 [2,6,9,1,0,0,5,0,0,3,4] [] [] t76973 = true := by
  decide +kernel
def t76972 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76972_ok : checkTreeNode 12 85 10 [2,6,0,1,0,0,5,0,0,3,4] [9] [] t76972 = true := by
  decide +kernel
def t76971 : CertTree := (.branch false t116075 [(2,t116076),(4,t116077),(6,t116078),(7,t116079)])
theorem t76971_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,0,9,3,4] [] [] t76971 = true := by
  dsimp only [t76971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116075_ok,t116076_ok,t116077_ok,t116078_ok,t116079_ok]
  decide +kernel
def t76970 : CertTree := (.branch false t116070 [(2,t116071),(4,t116072),(6,t116073),(8,t116074)])
theorem t76970_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,9,0,3,4] [] [] t76970 = true := by
  dsimp only [t76970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116070_ok,t116071_ok,t116072_ok,t116073_ok,t116074_ok]
  decide +kernel
def t76969 : CertTree := (.branch false t116065 [(2,t116066),(4,t116067),(7,t116068),(8,t116069)])
theorem t76969_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,9,0,0,3,4] [] [] t76969 = true := by
  dsimp only [t76969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116065_ok,t116066_ok,t116067_ok,t116068_ok,t116069_ok]
  decide +kernel
def t76968 : CertTree := (.dual 9998 [(476,p 0xbaeb94730839441c834618830c2),(476,p 0xbae890730739439c834518820c2),(953,p 0xaa239ce)] [])
theorem t76968_ok : checkTreeNode 12 85 10 [2,6,0,1,9,5,0,0,0,3,4] [] [] t76968 = true := by
  decide +kernel
def t76967 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t76967_ok : checkTreeNode 12 85 10 [2,6,9,1,0,5,0,0,0,3,4] [] [] t76967 = true := by
  decide +kernel
def t76966 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76966_ok : checkTreeNode 12 85 10 [2,6,0,1,0,5,0,0,0,3,4] [9] [] t76966 = true := by
  decide +kernel
def t76965 : CertTree := (.branch false t116060 [(2,t116061),(4,t116062),(6,t116063),(7,t116064)])
theorem t76965_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,0,9,3,5] [] [] t76965 = true := by
  dsimp only [t76965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116060_ok,t116061_ok,t116062_ok,t116063_ok,t116064_ok]
  decide +kernel
def t76964 : CertTree := (.branch false t116055 [(2,t116056),(4,t116057),(6,t116058),(8,t116059)])
theorem t76964_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,9,0,3,5] [] [] t76964 = true := by
  dsimp only [t76964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116055_ok,t116056_ok,t116057_ok,t116058_ok,t116059_ok]
  decide +kernel
def t76963 : CertTree := (.branch false t116050 [(2,t116051),(4,t116052),(7,t116053),(8,t116054)])
theorem t76963_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,9,0,0,3,5] [] [] t76963 = true := by
  dsimp only [t76963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116050_ok,t116051_ok,t116052_ok,t116053_ok,t116054_ok]
  decide +kernel
def t76962 : CertTree := (.dual 10 [(1,p 0xbaea90730739439c834518828c2),(1,p 0xaa239ce),(1,p 0x2239ce)] [])
theorem t76962_ok : checkTreeNode 12 85 10 [2,4,0,1,9,7,0,0,0,3,5] [] [] t76962 = true := by
  decide +kernel
def t76961 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t76961_ok : checkTreeNode 12 85 10 [2,4,9,1,0,7,0,0,0,3,5] [] [] t76961 = true := by
  decide +kernel
def t76960 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t76960_ok : checkTreeNode 12 85 10 [2,4,0,1,0,7,0,0,0,3,5] [9] [] t76960 = true := by
  decide +kernel
def t41625 : CertTree := (.branch false t76972 [(2,t76973),(4,t76974),(5,t76975),(7,t76976),(8,t76977)])
theorem t41625_ok : checkTreeNode 12 85 9 [2,6,0,1,0,0,5,0,0,3,4] [] [] t41625 = true := by
  dsimp only [t41625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76972_ok,t76973_ok,t76974_ok,t76975_ok,t76976_ok,t76977_ok]
  decide +kernel
def t41624 : CertTree := (.branch false t76966 [(2,t76967),(4,t76968),(6,t76969),(7,t76970),(8,t76971)])
theorem t41624_ok : checkTreeNode 12 85 9 [2,6,0,1,0,5,0,0,0,3,4] [] [] t41624 = true := by
  dsimp only [t41624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76966_ok,t76967_ok,t76968_ok,t76969_ok,t76970_ok,t76971_ok]
  decide +kernel
def t41623 : CertTree := (.branch false t76960 [(2,t76961),(4,t76962),(6,t76963),(7,t76964),(8,t76965)])
theorem t41623_ok : checkTreeNode 12 85 9 [2,4,0,1,0,7,0,0,0,3,5] [] [] t41623 = true := by
  dsimp only [t41623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76960_ok,t76961_ok,t76962_ok,t76963_ok,t76964_ok,t76965_ok]
  decide +kernel
def t20577 : CertTree := (.advance 0 2 t41625)
theorem t20577_ok : checkTreeNode 12 85 8 [2,6,0,1,0,0,5,0,0,3,4] [] [] t20577 = true := by
  dsimp only [t20577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41625_ok]
  decide +kernel
def t20576 : CertTree := (.advance 0 2 t41624)
theorem t20576_ok : checkTreeNode 12 85 8 [2,6,0,1,0,5,0,0,0,3,4] [] [] t20576 = true := by
  dsimp only [t20576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41624_ok]
  decide +kernel
def t20575 : CertTree := (.dual 8 [(1,p 0xbaa89e39482c518820c2),(1,p 0x318c)] [])
theorem t20575_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,0,7,3,5] [] [] t20575 = true := by
  decide +kernel
def t20574 : CertTree := (.dual 8 [(1,p 0x172d282a89e39482c518820c2),(1,p 0x318c)] [])
theorem t20574_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,7,0,3,5] [] [] t20574 = true := by
  decide +kernel
def t20573 : CertTree := (.dual 8 [(1,p 0x175ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t20573_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,7,0,0,3,5] [] [] t20573 = true := by
  decide +kernel
def t20572 : CertTree := (.advance 9 11 t41623)
theorem t20572_ok : checkTreeNode 12 85 8 [2,4,0,1,0,7,0,0,0,3,5] [] [] t20572 = true := by
  dsimp only [t20572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41623_ok]
  decide +kernel
def t20571 : CertTree := (.conflictDup 3 5 9 11)
theorem t20571_ok : checkTreeNode 12 85 8 [2,4,0,1,7,0,0,0,0,3,5] [] [] t20571 = true := by
  decide +kernel
def t20570 : CertTree := (.conflictDup 2 4 9 11)
theorem t20570_ok : checkTreeNode 12 85 8 [2,4,7,1,0,0,0,0,0,3,5] [] [] t20570 = true := by
  decide +kernel
def t20569 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t20569_ok : checkTreeNode 12 85 8 [2,4,0,1,0,0,0,0,0,3,5] [7] [] t20569 = true := by
  decide +kernel
def t9549 : CertTree := (.dual 10 [(1,p 0xb9683913c72905922082),(1,p 0x10840f2c529048a1082),(1,p 0x34529438a1082)] [])
theorem t9549_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,0,6,3,4] [] [] t9549 = true := by
  decide +kernel
def t9548 : CertTree := (.dual 9997 [(588,p 0x172d281693934472906962882),(588,p 0x172d281293913c62905922082),(589,p 0x18c60a1082)] [])
theorem t9548_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,6,0,3,4] [] [] t9548 = true := by
  decide +kernel
def t9547 : CertTree := (.dual 10003 [(952,p 0x175ca41c420c3c72905922082),(477,p 0x1754841c420c3c72905922082),(1428,p 0x1084)] [])
theorem t9547_ok : checkTreeNode 12 85 7 [2,0,0,1,0,6,5,0,0,3,4] [] [] t9547 = true := by
  decide +kernel
def t9546 : CertTree := (.conflictDup 3 5 9 11)
theorem t9546_ok : checkTreeNode 12 85 7 [2,0,0,1,6,0,5,0,0,3,4] [] [] t9546 = true := by
  decide +kernel
def t9545 : CertTree := (.conflictDup 2 4 9 11)
theorem t9545_ok : checkTreeNode 12 85 7 [2,0,6,1,0,0,5,0,0,3,4] [] [] t9545 = true := by
  decide +kernel
def t9544 : CertTree := (.advance 9 11 t20577)
theorem t9544_ok : checkTreeNode 12 85 7 [2,6,0,1,0,0,5,0,0,3,4] [] [] t9544 = true := by
  dsimp only [t9544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20577_ok]
  decide +kernel
def t9543 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t9543_ok : checkTreeNode 12 85 7 [2,0,0,1,0,0,5,0,0,3,4] [6] [] t9543 = true := by
  decide +kernel
def t9542 : CertTree := (.dual 10003 [(1429,p 0xba641cc3c72905922082),(714,p 0xa1082)] [])
theorem t9542_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,0,6,3,4] [] [] t9542 = true := by
  decide +kernel
def t9541 : CertTree := (.dual 9997 [(588,p 0x172d282e51cc4482906962882),(588,p 0x172d282241cc3462905922082),(1765,p 0x1084)] [])
theorem t9541_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,6,0,3,4] [] [] t9541 = true := by
  decide +kernel
def t9540 : CertTree := (.dual 10003 [(952,p 0x175ca41c420c3c72905922082),(477,p 0x1754841c420c3c72905922082),(1428,p 0x1084)] [])
theorem t9540_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,6,0,0,3,4] [] [] t9540 = true := by
  decide +kernel
def t9539 : CertTree := (.conflictDup 3 5 9 11)
theorem t9539_ok : checkTreeNode 12 85 7 [2,0,0,1,6,5,0,0,0,3,4] [] [] t9539 = true := by
  decide +kernel
def t9538 : CertTree := (.conflictDup 2 4 9 11)
theorem t9538_ok : checkTreeNode 12 85 7 [2,0,6,1,0,5,0,0,0,3,4] [] [] t9538 = true := by
  decide +kernel
def t9537 : CertTree := (.advance 9 11 t20576)
theorem t9537_ok : checkTreeNode 12 85 7 [2,6,0,1,0,5,0,0,0,3,4] [] [] t9537 = true := by
  dsimp only [t9537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20576_ok]
  decide +kernel
def t9536 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t9536_ok : checkTreeNode 12 85 7 [2,0,0,1,0,5,0,0,0,3,4] [6] [] t9536 = true := by
  decide +kernel
def t9535 : CertTree := (.branch false t20569 [(2,t20570),(4,t20571),(5,t20572),(6,t20573),(7,t20574),(8,t20575)])
theorem t9535_ok : checkTreeNode 12 85 7 [2,4,0,1,0,0,0,0,0,3,5] [] [] t9535 = true := by
  dsimp only [t9535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20569_ok,t20570_ok,t20571_ok,t20572_ok,t20573_ok,t20574_ok,t20575_ok]
  decide +kernel
def t3800 : CertTree := (.dual 10000 [(278,p 0x175513c72905922082),(833,p 0x174d13c62905922082),(139,p 0x153cf34629048a1082),(972,p 0x113cf2c529048a1082),(556,p 0x113cd14a50a1082)] [])
theorem t3800_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,0,5,3,4] [] [] t3800 = true := by
  decide +kernel
def t3799 : CertTree := (.dual 9997 [(588,p 0x2e5a505d34482906962882),(588,p 0x2e5a504d13462905922082),(589,p 0x18c60a1082)] [])
theorem t3799_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,5,0,3,4] [] [] t3799 = true := by
  decide +kernel
def t3798 : CertTree := (.branch false t9543 [(1,t9544),(2,t9545),(4,t9546),(5,t9547),(7,t9548),(8,t9549)])
theorem t3798_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,5,0,0,3,4] [] [] t3798 = true := by
  dsimp only [t3798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9543_ok,t9544_ok,t9545_ok,t9546_ok,t9547_ok,t9548_ok,t9549_ok]
  decide +kernel
def t3797 : CertTree := (.branch false t9536 [(1,t9537),(2,t9538),(4,t9539),(6,t9540),(7,t9541),(8,t9542)])
theorem t3797_ok : checkTreeNode 12 85 6 [2,0,0,1,0,5,0,0,0,3,4] [] [] t3797 = true := by
  dsimp only [t3797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9536_ok,t9537_ok,t9538_ok,t9539_ok,t9540_ok,t9541_ok,t9542_ok]
  decide +kernel
def t3796 : CertTree := (.dual 10 [(1,p 0x2ebaa89062873106962882),(1,p 0x1544f18c60a1082)] [])
theorem t3796_ok : checkTreeNode 12 85 6 [2,0,0,1,5,0,0,0,0,3,4] [] [] t3796 = true := by
  decide +kernel
def t3795 : CertTree := (.dual 9999 [(312,p 0x2ebaa89e394818a3162882),(626,p 0x2eba689e314814a3122082),(624,p 0x2eaa289a314814a3122082),(625,p 0x1e318c),(626,p 0x39ce)] [])
theorem t3795_ok : checkTreeNode 12 85 6 [2,0,5,1,0,0,0,0,0,3,4] [] [] t3795 = true := by
  decide +kernel
def t3794 : CertTree := (.conflictDup 0 2 9 11)
theorem t3794_ok : checkTreeNode 12 85 6 [2,5,0,1,0,0,0,0,0,3,4] [] [] t3794 = true := by
  decide +kernel
def t3793 : CertTree := (.dual 48 [(2,p 0x5d75d34472906962882),(1,p 0x5d74d13c62905922082),(2,p 0x5d74513c62904922082),(3,p 0x5d144f34529038e1882),(1,p 0x113cd14a50a1082)] [])
theorem t3793_ok : checkTreeNode 12 85 6 [2,0,0,1,0,0,0,0,0,3,4] [5] [] t3793 = true := by
  decide +kernel
def t3792 : CertTree := (.advance 0 2 t9535)
theorem t3792_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,0,0,3,5] [] [] t3792 = true := by
  dsimp only [t3792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9535_ok]
  decide +kernel
def t3791 : CertTree := (.dual 10004 [(146,p 0xb96b50b5a4baeba241483c718830c2),(631,p 0xb96b50b5a4baa89e39482c518820c2),(485,p 0xb96b50b5a4ba289e314824418820c2),(49,p 0x172d6a1e7962948),(48,p 0x172d6a1e6962948),(49,p 0x172d6a1e318c),(4369,p 0x5ad6)] [])
theorem t3791_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,0,5,3,0] [] [] t3791 = true := by
  decide +kernel
def t3790 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a8a231482c518820c2),(454,p 0xb96b5172d28268a231482c518820c2),(455,p 0xb96b5172d28268a2314824418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t3790_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,5,0,3,0] [] [] t3790 = true := by
  decide +kernel
def t3789 : CertTree := (.dual 10004 [(146,p 0xb96b5175cb41cba241483c718830c2),(631,p 0xb96b5175ca41c89e39482c518820c2),(485,p 0xb96b5175c841c89e314824418820c2),(49,p 0xb96b50a4a47962948),(48,p 0xb96b50a4a46962948),(49,p 0xb96b50a4a4318c),(4369,p 0x5ad6)] [])
theorem t3789_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,5,0,0,3,0] [] [] t3789 = true := by
  decide +kernel
def t3788 : CertTree := (.dual 9999 [(769,p 0xb96b5175d320e61e39482c418820c2),(769,p 0xb96b5175d120e61e394824418820c2),(3847,p 0x5ad6)] [])
theorem t3788_ok : checkTreeNode 12 85 6 [2,4,0,1,0,5,0,0,0,3,0] [] [] t3788 = true := by
  decide +kernel
def t3787 : CertTree := (.conflictDup 0 2 3 5)
theorem t3787_ok : checkTreeNode 12 85 6 [2,4,0,1,5,0,0,0,0,3,0] [] [] t3787 = true := by
  decide +kernel
def t3786 : CertTree := (.conflictDup 0 2 2 4)
theorem t3786_ok : checkTreeNode 12 85 6 [2,4,5,1,0,0,0,0,0,3,0] [] [] t3786 = true := by
  decide +kernel
def t3785 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394834518828c2),(1,p 0x172d6a2eba689e31482c418820c2),(2,p 0x172d6a2eba289e314824418820c2),(3,p 0x172d6a2e8a279a29481c318818c2),(1,p 0x172d6a2279a294a),(15,p 0x5ad6)] [])
theorem t3785_ok : checkTreeNode 12 85 6 [2,4,0,1,0,0,0,0,0,3,0] [5] [] t3785 = true := by
  decide +kernel
def t1231 : CertTree := (.branch false t3793 [(1,t3794),(2,t3795),(4,t3796),(5,t3797),(6,t3798),(7,t3799),(8,t3800)])
theorem t1231_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,0,0,3,4] [] [] t1231 = true := by
  dsimp only [t1231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3793_ok,t3794_ok,t3795_ok,t3796_ok,t3797_ok,t3798_ok,t3799_ok,t3800_ok]
  decide +kernel
def t1230 : CertTree := (.dual 10002 [(682,p 0x172d6a16b4975513c72905922082),(454,p 0x172d6a16b4974cf3c72905922082),(228,p 0x172d6a16b49744f3462905922082),(227,p 0x172d6a16b4953cf34629048a1082),(682,p 0xb96b50f18c60a1082)] [])
theorem t1230_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,0,4,3,0] [] [] t1230 = true := by
  decide +kernel
def t1229 : CertTree := (.dual 9998 [(588,p 0x172d6a2e5a505d34482906962882),(588,p 0x172d6a2e5a504d13462905922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t1229_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,4,0,3,0] [] [] t1229 = true := by
  decide +kernel
def t1228 : CertTree := (.dual 10003 [(1429,p 0x172d6a2ea9483913c72905922082),(714,p 0x2d6b0a1082)] [])
theorem t1228_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,4,0,0,3,0] [] [] t1228 = true := by
  decide +kernel
def t1227 : CertTree := (.dual 10003 [(1429,p 0x172d6a2eba641cc3c72905922082),(1428,p 0xb5ac1084)] [])
theorem t1227_ok : checkTreeNode 12 85 5 [2,0,0,1,0,4,0,0,0,3,0] [] [] t1227 = true := by
  decide +kernel
def t1226 : CertTree := (.dual 10002 [(531,p 0x172d6a2ebae99062873106962882),(439,p 0x172d6a2eba688e62873106962882),(151,p 0x172d6a2ea9e68c628631048a1082),(19,p 0x5cb5a8ba679a318a18c40a1082),(15,p 0x5cb5a8aa679a318a18c40a1082),(19,p 0x5cb5a8aa279a318a18c40a1082),(351,p 0xb96b51544f18c60a1082),(195,p 0x2e5ad444f18c60a1082),(20,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t1226_ok : checkTreeNode 12 85 5 [2,0,0,1,4,0,0,0,0,3,0] [] [] t1226 = true := by
  decide +kernel
def t1225 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae9a2394818a3162882),(1,p 0x172d6a2eba689e314814a3122082),(2,p 0xb96b5175d144f18a4122082),(3,p 0xb96b5174513cd14a40e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t1225_ok : checkTreeNode 12 85 5 [2,0,4,1,0,0,0,0,0,3,0] [] [] t1225 = true := by
  decide +kernel
def t1224 : CertTree := (.branch false t3785 [(2,t3786),(4,t3787),(5,t3788),(6,t3789),(7,t3790),(8,t3791),(10,t3792)])
theorem t1224_ok : checkTreeNode 12 85 5 [2,4,0,1,0,0,0,0,0,3,0] [] [] t1224 = true := by
  dsimp only [t1224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3785_ok,t3786_ok,t3787_ok,t3788_ok,t3789_ok,t3790_ok,t3791_ok,t3792_ok]
  decide +kernel
def t1223 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d34472906962882),(1,p 0x2e5ad45d74d13c62905922082),(2,p 0x2e5ad45d74513c62904922082),(3,p 0x2e5ad45d144f34529038e1882),(1,p 0xb96b5113cd14a50a1082),(15,p 0x5ad6)] [])
theorem t1223_ok : checkTreeNode 12 85 5 [2,0,0,1,0,0,0,0,0,3,0] [4] [] t1223 = true := by
  decide +kernel
def t301 : CertTree := (.dual 48 [(2,p 0x2ebaeba688e520d2cb),(1,p 0x2ebae9a278c520b249),(2,p 0x2ebae8a278c5209249),(3,p 0x2eba289e68a52071c7),(1,p 0x2d4a2279a294a145),(15,p 0x3)] [])
theorem t301_ok : checkTreeNode 12 85 4 [0,0,0,1,0,0,0,0,0,0,2] [3] [] t301 = true := by
  decide +kernel
def t279 : CertTree := (.branch false t1223 [(1,t1224),(2,t1225),(4,t1226),(5,t1227),(6,t1228),(7,t1229),(8,t1230),(10,t1231)])
theorem t279_ok : checkTreeNode 12 85 4 [2,0,0,1,0,0,0,0,0,3,0] [] [] t279 = true := by
  dsimp only [t279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1223_ok,t1224_ok,t1225_ok,t1226_ok,t1227_ok,t1228_ok,t1229_ok,t1230_ok,t1231_ok]
  decide +kernel
end Pure12L85
