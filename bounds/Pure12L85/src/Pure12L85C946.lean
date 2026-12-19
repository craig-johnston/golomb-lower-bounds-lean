import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210490 : CertTree := (.conflictDup 3 6 7 11)
theorem t210490_ok : checkTreeNode 12 85 17 [1,3,10,8,16,6,9,11,12,5,2] [] [] t210490 = true := by
  decide +kernel
def t210489 : CertTree := (.dual 48 [(2,p 0x111ca40c51852882942),(1,p 0x3c62902946),(2,p 0x1e3148),(3,p 0x1a2948),(1,p 0x294a)] [])
theorem t210489_ok : checkTreeNode 12 85 17 [1,3,10,8,0,6,9,11,12,5,2] [16] [] t210489 = true := by
  decide +kernel
def t209064 : CertTree := (.branch false t210489 [(4,t210490)])
theorem t209064_ok : checkTreeNode 12 85 16 [1,3,10,8,0,6,9,11,12,5,2] [] [] t209064 = true := by
  dsimp only [t209064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210489_ok,t210490_ok]
  decide +kernel
def t204618 : CertTree := (.advance 5 7 t209064)
theorem t204618_ok : checkTreeNode 12 85 15 [1,3,10,8,0,6,9,11,12,5,2] [] [] t204618 = true := by
  dsimp only [t204618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209064_ok]
  decide +kernel
def t193555 : CertTree := (.conflictDup 0 3 8 10)
theorem t193555_ok : checkTreeNode 12 85 14 [1,3,13,11,9,6,8,10,12,5,2] [] [] t193555 = true := by
  decide +kernel
def t193554 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193554_ok : checkTreeNode 12 85 14 [1,3,0,11,9,6,8,10,12,5,2] [13] [] t193554 = true := by
  decide +kernel
def t193553 : CertTree := (.conflictDup 0 3 8 10)
theorem t193553_ok : checkTreeNode 12 85 14 [1,3,13,8,10,6,9,11,12,5,2] [] [] t193553 = true := by
  decide +kernel
def t193552 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t193552_ok : checkTreeNode 12 85 14 [1,3,0,8,10,6,9,11,12,5,2] [13] [] t193552 = true := by
  decide +kernel
def t193551 : CertTree := (.advance 0 3 t204618)
theorem t193551_ok : checkTreeNode 12 85 14 [1,3,10,8,0,6,9,11,12,5,2] [] [] t193551 = true := by
  dsimp only [t193551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204618_ok]
  decide +kernel
def t171042 : CertTree := (.conflictDup 6 8 8 10)
theorem t171042_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,9,12,5,2] [] [] t171042 = true := by
  decide +kernel
def t171041 : CertTree := (.conflictDup 2 4 5 8)
theorem t171041_ok : checkTreeNode 12 85 13 [1,3,12,11,10,6,8,9,0,5,2] [] [] t171041 = true := by
  decide +kernel
def t171040 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171040_ok : checkTreeNode 12 85 13 [1,3,0,11,10,6,8,9,0,5,2] [12] [] t171040 = true := by
  decide +kernel
def t171039 : CertTree := (.conflictDup 4 6 8 11)
theorem t171039_ok : checkTreeNode 12 85 13 [1,3,0,10,12,6,8,9,11,5,2] [] [] t171039 = true := by
  decide +kernel
def t171038 : CertTree := (.conflictDup 0 3 8 10)
theorem t171038_ok : checkTreeNode 12 85 13 [1,3,12,10,0,6,8,9,11,5,2] [] [] t171038 = true := by
  decide +kernel
def t171037 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171037_ok : checkTreeNode 12 85 13 [1,3,0,10,0,6,8,9,11,5,2] [12] [] t171037 = true := by
  decide +kernel
def t171036 : CertTree := (.branch false t193554 [(2,t193555)])
theorem t171036_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,8,10,12,5,2] [] [] t171036 = true := by
  dsimp only [t171036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193554_ok,t193555_ok]
  decide +kernel
def t171035 : CertTree := (.conflictDup 2 4 4 7)
theorem t171035_ok : checkTreeNode 12 85 13 [1,3,12,11,9,6,8,10,0,5,2] [] [] t171035 = true := by
  decide +kernel
def t171034 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171034_ok : checkTreeNode 12 85 13 [1,3,0,11,9,6,8,10,0,5,2] [12] [] t171034 = true := by
  decide +kernel
def t171033 : CertTree := (.conflictDup 4 7 7 9)
theorem t171033_ok : checkTreeNode 12 85 13 [1,3,0,10,9,6,8,12,11,5,2] [] [] t171033 = true := by
  decide +kernel
def t171032 : CertTree := (.conflictDup 0 3 8 10)
theorem t171032_ok : checkTreeNode 12 85 13 [1,3,12,10,9,6,8,0,11,5,2] [] [] t171032 = true := by
  decide +kernel
def t171031 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t171031_ok : checkTreeNode 12 85 13 [1,3,0,10,9,6,8,0,11,5,2] [12] [] t171031 = true := by
  decide +kernel
def t171030 : CertTree := (.conflictDup 4 7 7 10)
theorem t171030_ok : checkTreeNode 12 85 13 [1,3,0,9,12,6,8,11,10,5,2] [] [] t171030 = true := by
  decide +kernel
def t171029 : CertTree := (.conflictDup 1 3 8 10)
theorem t171029_ok : checkTreeNode 12 85 13 [1,3,12,9,0,6,8,11,10,5,2] [] [] t171029 = true := by
  decide +kernel
def t171028 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171028_ok : checkTreeNode 12 85 13 [1,3,0,9,0,6,8,11,10,5,2] [12] [] t171028 = true := by
  decide +kernel
def t171027 : CertTree := (.conflictDup 4 6 8 10)
theorem t171027_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,8,10,12,5,2] [] [] t171027 = true := by
  decide +kernel
def t171026 : CertTree := (.conflictDup 1 4 5 8)
theorem t171026_ok : checkTreeNode 12 85 13 [1,3,12,9,11,6,8,10,0,5,2] [] [] t171026 = true := by
  decide +kernel
def t171025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171025_ok : checkTreeNode 12 85 13 [1,3,0,9,11,6,8,10,0,5,2] [12] [] t171025 = true := by
  decide +kernel
def t171024 : CertTree := (.conflictDup 5 7 8 10)
theorem t171024_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,9,12,5,2] [] [] t171024 = true := by
  decide +kernel
def t171023 : CertTree := (.conflictDup 0 4 5 8)
theorem t171023_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,11,9,0,5,2] [] [] t171023 = true := by
  decide +kernel
def t171022 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171022_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,11,9,0,5,2] [12] [] t171022 = true := by
  decide +kernel
def t171021 : CertTree := (.conflictDup 3 6 7 10)
theorem t171021_ok : checkTreeNode 12 85 13 [1,3,0,12,8,6,9,10,11,5,2] [] [] t171021 = true := by
  decide +kernel
def t171020 : CertTree := (.conflictDup 0 3 8 10)
theorem t171020_ok : checkTreeNode 12 85 13 [1,3,12,0,8,6,9,10,11,5,2] [] [] t171020 = true := by
  decide +kernel
def t171019 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171019_ok : checkTreeNode 12 85 13 [1,3,0,0,8,6,9,10,11,5,2] [12] [] t171019 = true := by
  decide +kernel
def t171018 : CertTree := (.conflictDup 4 7 7 9)
theorem t171018_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,9,11,12,5,2] [] [] t171018 = true := by
  decide +kernel
def t171017 : CertTree := (.conflictDup 0 4 5 8)
theorem t171017_ok : checkTreeNode 12 85 13 [1,3,12,10,8,6,9,11,0,5,2] [] [] t171017 = true := by
  decide +kernel
def t171016 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171016_ok : checkTreeNode 12 85 13 [1,3,0,10,8,6,9,11,0,5,2] [12] [] t171016 = true := by
  decide +kernel
def t171015 : CertTree := (.conflictDup 5 7 8 11)
theorem t171015_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,12,10,11,5,2] [] [] t171015 = true := by
  decide +kernel
def t171014 : CertTree := (.conflictDup 0 3 8 10)
theorem t171014_ok : checkTreeNode 12 85 13 [1,3,12,9,8,6,0,10,11,5,2] [] [] t171014 = true := by
  decide +kernel
def t171013 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t171013_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,0,10,11,5,2] [12] [] t171013 = true := by
  decide +kernel
def t171012 : CertTree := (.conflictDup 3 5 8 10)
theorem t171012_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,10,11,12,5,2] [] [] t171012 = true := by
  decide +kernel
def t171011 : CertTree := (.conflictDup 2 4 6 8)
theorem t171011_ok : checkTreeNode 12 85 13 [1,3,12,9,8,6,10,11,0,5,2] [] [] t171011 = true := by
  decide +kernel
def t171010 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171010_ok : checkTreeNode 12 85 13 [1,3,0,9,8,6,10,11,0,5,2] [12] [] t171010 = true := by
  decide +kernel
def t171009 : CertTree := (.conflictDup 3 6 7 11)
theorem t171009_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,11,10,9,5,2] [] [] t171009 = true := by
  decide +kernel
def t171008 : CertTree := (.conflictDup 0 3 8 11)
theorem t171008_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,11,10,9,5,2] [] [] t171008 = true := by
  decide +kernel
def t171007 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171007_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,11,10,9,5,2] [12] [] t171007 = true := by
  decide +kernel
def t171006 : CertTree := (.conflictDup 5 7 8 10)
theorem t171006_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,11,9,12,5,2] [] [] t171006 = true := by
  decide +kernel
def t171005 : CertTree := (.conflictDup 2 4 6 8)
theorem t171005_ok : checkTreeNode 12 85 13 [1,3,12,8,10,6,11,9,0,5,2] [] [] t171005 = true := by
  decide +kernel
def t171004 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t171004_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,11,9,0,5,2] [12] [] t171004 = true := by
  decide +kernel
def t171003 : CertTree := (.conflictDup 2 4 8 11)
theorem t171003_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,0,9,12,5,2] [] [] t171003 = true := by
  decide +kernel
def t171002 : CertTree := (.conflictDup 3 5 5 7)
theorem t171002_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,12,9,0,5,2] [] [] t171002 = true := by
  decide +kernel
def t171001 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171001_ok : checkTreeNode 12 85 13 [1,3,11,8,10,6,0,9,0,5,2] [12] [] t171001 = true := by
  decide +kernel
def t171000 : CertTree := (.conflictDup 5 7 8 10)
theorem t171000_ok : checkTreeNode 12 85 13 [1,3,10,8,0,6,11,9,12,5,2] [] [] t171000 = true := by
  decide +kernel
def t170999 : CertTree := (.conflictDup 3 5 6 8)
theorem t170999_ok : checkTreeNode 12 85 13 [1,3,10,8,12,6,11,9,0,5,2] [] [] t170999 = true := by
  decide +kernel
def t170998 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t170998_ok : checkTreeNode 12 85 13 [1,3,10,8,0,6,11,9,0,5,2] [12] [] t170998 = true := by
  decide +kernel
def t170997 : CertTree := (.conflictDup 3 5 8 11)
theorem t170997_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,0,9,12,5,2] [] [] t170997 = true := by
  decide +kernel
def t170996 : CertTree := (.conflictDup 1 4 6 8)
theorem t170996_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,12,9,0,5,2] [] [] t170996 = true := by
  decide +kernel
def t170995 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170995_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,0,9,0,5,2] [12] [] t170995 = true := by
  decide +kernel
def t170994 : CertTree := (.conflictDup 4 6 8 11)
theorem t170994_ok : checkTreeNode 12 85 13 [1,3,0,8,12,6,9,10,11,5,2] [] [] t170994 = true := by
  decide +kernel
def t170993 : CertTree := (.conflictDup 0 3 8 10)
theorem t170993_ok : checkTreeNode 12 85 13 [1,3,12,8,0,6,9,10,11,5,2] [] [] t170993 = true := by
  decide +kernel
def t170992 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170992_ok : checkTreeNode 12 85 13 [1,3,0,8,0,6,9,10,11,5,2] [12] [] t170992 = true := by
  decide +kernel
def t170991 : CertTree := (.branch false t193552 [(2,t193553)])
theorem t170991_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,9,11,12,5,2] [] [] t170991 = true := by
  dsimp only [t170991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193552_ok,t193553_ok]
  decide +kernel
def t170990 : CertTree := (.conflictDup 2 4 6 8)
theorem t170990_ok : checkTreeNode 12 85 13 [1,3,12,8,10,6,9,11,0,5,2] [] [] t170990 = true := by
  decide +kernel
def t170989 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170989_ok : checkTreeNode 12 85 13 [1,3,0,8,10,6,9,11,0,5,2] [12] [] t170989 = true := by
  decide +kernel
def t170988 : CertTree := (.advance 1 3 t193551)
theorem t170988_ok : checkTreeNode 12 85 13 [1,3,10,8,0,6,9,11,12,5,2] [] [] t170988 = true := by
  dsimp only [t170988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193551_ok]
  decide +kernel
def t170987 : CertTree := (.conflictDup 3 5 6 8)
theorem t170987_ok : checkTreeNode 12 85 13 [1,3,10,8,12,6,9,11,0,5,2] [] [] t170987 = true := by
  decide +kernel
def t170986 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t170986_ok : checkTreeNode 12 85 13 [1,3,10,8,0,6,9,11,0,5,2] [12] [] t170986 = true := by
  decide +kernel
def t170985 : CertTree := (.conflictDup 3 5 8 11)
theorem t170985_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,9,0,12,5,2] [] [] t170985 = true := by
  decide +kernel
def t170984 : CertTree := (.conflictDup 1 4 6 8)
theorem t170984_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,9,12,0,5,2] [] [] t170984 = true := by
  decide +kernel
def t170983 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t170983_ok : checkTreeNode 12 85 13 [1,3,10,8,11,6,9,0,0,5,2] [12] [] t170983 = true := by
  decide +kernel
def t170982 : CertTree := (.conflictDup 5 7 8 11)
theorem t170982_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,12,10,11,5,2] [] [] t170982 = true := by
  decide +kernel
def t170981 : CertTree := (.conflictDup 0 3 8 10)
theorem t170981_ok : checkTreeNode 12 85 13 [1,3,12,8,9,6,0,10,11,5,2] [] [] t170981 = true := by
  decide +kernel
def t170980 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t170980_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,0,10,11,5,2] [12] [] t170980 = true := by
  decide +kernel
def t170979 : CertTree := (.conflictDup 3 5 8 10)
theorem t170979_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,10,11,12,5,2] [] [] t170979 = true := by
  decide +kernel
def t170978 : CertTree := (.conflictDup 0 3 5 7)
theorem t170978_ok : checkTreeNode 12 85 13 [1,3,12,8,9,6,10,11,0,5,2] [] [] t170978 = true := by
  decide +kernel
def t170977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t170977_ok : checkTreeNode 12 85 13 [1,3,0,8,9,6,10,11,0,5,2] [12] [] t170977 = true := by
  decide +kernel
def t170976 : CertTree := (.conflictDup 3 5 8 10)
theorem t170976_ok : checkTreeNode 12 85 13 [1,3,10,8,9,6,0,11,12,5,2] [] [] t170976 = true := by
  decide +kernel
def t170975 : CertTree := (.conflictDup 3 6 6 8)
theorem t170975_ok : checkTreeNode 12 85 13 [1,3,10,8,9,6,12,11,0,5,2] [] [] t170975 = true := by
  decide +kernel
def t170974 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t170974_ok : checkTreeNode 12 85 13 [1,3,10,8,9,6,0,11,0,5,2] [12] [] t170974 = true := by
  decide +kernel
def t170973 : CertTree := (.conflictDup 3 6 6 9)
theorem t170973_ok : checkTreeNode 12 85 13 [1,3,0,12,6,10,11,9,8,5,2] [] [] t170973 = true := by
  decide +kernel
def t170972 : CertTree := (.conflictDup 1 3 8 11)
theorem t170972_ok : checkTreeNode 12 85 13 [1,3,12,0,6,10,11,9,8,5,2] [] [] t170972 = true := by
  decide +kernel
def t170971 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170971_ok : checkTreeNode 12 85 13 [1,3,0,0,6,10,11,9,8,5,2] [12] [] t170971 = true := by
  decide +kernel
def t170970 : CertTree := (.conflictDup 3 6 6 9)
theorem t170970_ok : checkTreeNode 12 85 13 [1,3,0,10,6,12,11,9,8,5,2] [] [] t170970 = true := by
  decide +kernel
def t170969 : CertTree := (.conflictDup 1 3 8 11)
theorem t170969_ok : checkTreeNode 12 85 13 [1,3,12,10,6,0,11,9,8,5,2] [] [] t170969 = true := by
  decide +kernel
def t170968 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170968_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,11,9,8,5,2] [12] [] t170968 = true := by
  decide +kernel
def t170967 : CertTree := (.conflictDup 3 5 7 9)
theorem t170967_ok : checkTreeNode 12 85 13 [1,3,0,12,6,11,9,10,8,5,2] [] [] t170967 = true := by
  decide +kernel
def t170966 : CertTree := (.conflictDup 1 3 8 11)
theorem t170966_ok : checkTreeNode 12 85 13 [1,3,12,0,6,11,9,10,8,5,2] [] [] t170966 = true := by
  decide +kernel
def t170965 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170965_ok : checkTreeNode 12 85 13 [1,3,0,0,6,11,9,10,8,5,2] [12] [] t170965 = true := by
  decide +kernel
def t170964 : CertTree := (.conflictDup 4 6 7 9)
theorem t170964_ok : checkTreeNode 12 85 13 [1,3,0,11,6,12,9,10,8,5,2] [] [] t170964 = true := by
  decide +kernel
def t170963 : CertTree := (.conflictDup 1 3 8 11)
theorem t170963_ok : checkTreeNode 12 85 13 [1,3,12,11,6,0,9,10,8,5,2] [] [] t170963 = true := by
  decide +kernel
def t170962 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170962_ok : checkTreeNode 12 85 13 [1,3,0,11,6,0,9,10,8,5,2] [12] [] t170962 = true := by
  decide +kernel
def t170961 : CertTree := (.conflictDup 3 6 7 11)
theorem t170961_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,9,12,8,5,2] [] [] t170961 = true := by
  decide +kernel
def t170960 : CertTree := (.conflictDup 1 3 8 11)
theorem t170960_ok : checkTreeNode 12 85 13 [1,3,12,11,6,10,9,0,8,5,2] [] [] t170960 = true := by
  decide +kernel
def t170959 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170959_ok : checkTreeNode 12 85 13 [1,3,0,11,6,10,9,0,8,5,2] [12] [] t170959 = true := by
  decide +kernel
def t170958 : CertTree := (.conflictDup 3 6 6 9)
theorem t170958_ok : checkTreeNode 12 85 13 [1,3,0,10,6,12,9,11,8,5,2] [] [] t170958 = true := by
  decide +kernel
def t170957 : CertTree := (.conflictDup 1 3 8 11)
theorem t170957_ok : checkTreeNode 12 85 13 [1,3,12,10,6,0,9,11,8,5,2] [] [] t170957 = true := by
  decide +kernel
def t170956 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t170956_ok : checkTreeNode 12 85 13 [1,3,0,10,6,0,9,11,8,5,2] [12] [] t170956 = true := by
  decide +kernel
def t170955 : CertTree := (.conflictDup 3 6 7 11)
theorem t170955_ok : checkTreeNode 12 85 13 [1,3,0,10,6,11,9,12,8,5,2] [] [] t170955 = true := by
  decide +kernel
def t170954 : CertTree := (.conflictDup 1 3 8 11)
theorem t170954_ok : checkTreeNode 12 85 13 [1,3,12,10,6,11,9,0,8,5,2] [] [] t170954 = true := by
  decide +kernel
def t170953 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t170953_ok : checkTreeNode 12 85 13 [1,3,0,10,6,11,9,0,8,5,2] [12] [] t170953 = true := by
  decide +kernel
def t136080 : CertTree := (.conflictDup 4 6 8 10)
theorem t136080_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,9,11,5,2] [] [] t136080 = true := by
  decide +kernel
def t136079 : CertTree := (.branch false t171040 [(2,t171041),(8,t171042)])
theorem t136079_ok : checkTreeNode 12 85 12 [1,3,0,11,10,6,8,9,0,5,2] [] [] t136079 = true := by
  dsimp only [t136079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171040_ok,t171041_ok,t171042_ok]
  decide +kernel
def t136078 : CertTree := (.conflictDup 1 3 5 7)
theorem t136078_ok : checkTreeNode 12 85 12 [1,3,11,0,10,6,8,9,0,5,2] [] [] t136078 = true := by
  decide +kernel
def t136077 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136077_ok : checkTreeNode 12 85 12 [1,3,0,0,10,6,8,9,0,5,2] [11] [] t136077 = true := by
  decide +kernel
def t136076 : CertTree := (.branch false t171037 [(2,t171038),(4,t171039)])
theorem t136076_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,9,11,5,2] [] [] t136076 = true := by
  dsimp only [t136076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171037_ok,t171038_ok,t171039_ok]
  decide +kernel
def t136075 : CertTree := (.conflictDup 4 6 6 8)
theorem t136075_ok : checkTreeNode 12 85 12 [1,3,0,10,11,6,8,9,0,5,2] [] [] t136075 = true := by
  decide +kernel
def t136074 : CertTree := (.conflictDup 1 3 5 7)
theorem t136074_ok : checkTreeNode 12 85 12 [1,3,11,10,0,6,8,9,0,5,2] [] [] t136074 = true := by
  decide +kernel
def t136073 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136073_ok : checkTreeNode 12 85 12 [1,3,0,10,0,6,8,9,0,5,2] [11] [] t136073 = true := by
  decide +kernel
def t136072 : CertTree := (.conflictDup 6 8 8 11)
theorem t136072_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,8,10,11,5,2] [] [] t136072 = true := by
  decide +kernel
def t136071 : CertTree := (.branch false t171034 [(2,t171035),(8,t171036)])
theorem t136071_ok : checkTreeNode 12 85 12 [1,3,0,11,9,6,8,10,0,5,2] [] [] t136071 = true := by
  dsimp only [t136071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171034_ok,t171035_ok,t171036_ok]
  decide +kernel
def t136070 : CertTree := (.conflictDup 1 3 5 7)
theorem t136070_ok : checkTreeNode 12 85 12 [1,3,11,0,9,6,8,10,0,5,2] [] [] t136070 = true := by
  decide +kernel
def t136069 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136069_ok : checkTreeNode 12 85 12 [1,3,0,0,9,6,8,10,0,5,2] [11] [] t136069 = true := by
  decide +kernel
def t136068 : CertTree := (.branch false t171031 [(2,t171032),(7,t171033)])
theorem t136068_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,8,0,11,5,2] [] [] t136068 = true := by
  dsimp only [t136068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171031_ok,t171032_ok,t171033_ok]
  decide +kernel
def t136067 : CertTree := (.conflictDup 3 5 6 8)
theorem t136067_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,8,11,0,5,2] [] [] t136067 = true := by
  decide +kernel
def t136066 : CertTree := (.conflictDup 1 3 5 7)
theorem t136066_ok : checkTreeNode 12 85 12 [1,3,11,10,9,6,8,0,0,5,2] [] [] t136066 = true := by
  decide +kernel
def t136065 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136065_ok : checkTreeNode 12 85 12 [1,3,0,10,9,6,8,0,0,5,2] [11] [] t136065 = true := by
  decide +kernel
def t136064 : CertTree := (.branch false t171028 [(2,t171029),(4,t171030)])
theorem t136064_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,11,10,5,2] [] [] t136064 = true := by
  dsimp only [t136064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171028_ok,t171029_ok,t171030_ok]
  decide +kernel
def t136063 : CertTree := (.conflictDup 4 6 8 11)
theorem t136063_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,8,0,10,5,2] [] [] t136063 = true := by
  decide +kernel
def t136062 : CertTree := (.conflictDup 0 3 8 10)
theorem t136062_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,8,0,10,5,2] [] [] t136062 = true := by
  decide +kernel
def t136061 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t136061_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,0,10,5,2] [11] [] t136061 = true := by
  decide +kernel
def t136060 : CertTree := (.conflictDup 6 8 8 11)
theorem t136060_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,10,11,5,2] [] [] t136060 = true := by
  decide +kernel
def t136059 : CertTree := (.branch false t171025 [(2,t171026),(8,t171027)])
theorem t136059_ok : checkTreeNode 12 85 12 [1,3,0,9,11,6,8,10,0,5,2] [] [] t136059 = true := by
  dsimp only [t136059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171025_ok,t171026_ok,t171027_ok]
  decide +kernel
def t136058 : CertTree := (.conflictDup 0 4 5 8)
theorem t136058_ok : checkTreeNode 12 85 12 [1,3,11,9,0,6,8,10,0,5,2] [] [] t136058 = true := by
  decide +kernel
def t136057 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136057_ok : checkTreeNode 12 85 12 [1,3,0,9,0,6,8,10,0,5,2] [11] [] t136057 = true := by
  decide +kernel
def t136056 : CertTree := (.conflictDup 4 6 8 10)
theorem t136056_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,8,0,11,5,2] [] [] t136056 = true := by
  decide +kernel
def t136055 : CertTree := (.conflictDup 3 5 6 8)
theorem t136055_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,8,11,0,5,2] [] [] t136055 = true := by
  decide +kernel
def t136054 : CertTree := (.conflictDup 1 3 5 7)
theorem t136054_ok : checkTreeNode 12 85 12 [1,3,11,9,10,6,8,0,0,5,2] [] [] t136054 = true := by
  decide +kernel
def t136053 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136053_ok : checkTreeNode 12 85 12 [1,3,0,9,10,6,8,0,0,5,2] [11] [] t136053 = true := by
  decide +kernel
def t136052 : CertTree := (.conflictDup 5 7 8 11)
theorem t136052_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,11,9,10,5,2] [] [] t136052 = true := by
  decide +kernel
def t136051 : CertTree := (.conflictDup 3 5 7 9)
theorem t136051_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,0,9,10,5,2] [] [] t136051 = true := by
  decide +kernel
def t136050 : CertTree := (.conflictDup 0 3 8 10)
theorem t136050_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,0,9,10,5,2] [] [] t136050 = true := by
  decide +kernel
def t136049 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136049_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,0,9,10,5,2] [11] [] t136049 = true := by
  decide +kernel
def t136048 : CertTree := (.conflictDup 5 7 8 10)
theorem t136048_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,9,11,5,2] [] [] t136048 = true := by
  decide +kernel
def t136047 : CertTree := (.conflictDup 3 5 6 8)
theorem t136047_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,10,9,0,5,2] [] [] t136047 = true := by
  decide +kernel
def t136046 : CertTree := (.conflictDup 1 3 4 6)
theorem t136046_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,10,9,0,5,2] [] [] t136046 = true := by
  decide +kernel
def t136045 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136045_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,10,9,0,5,2] [11] [] t136045 = true := by
  decide +kernel
def t136044 : CertTree := (.conflictDup 3 5 8 11)
theorem t136044_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,9,11,5,2] [] [] t136044 = true := by
  decide +kernel
def t136043 : CertTree := (.branch false t171022 [(2,t171023),(8,t171024)])
theorem t136043_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,11,9,0,5,2] [] [] t136043 = true := by
  dsimp only [t136043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171022_ok,t171023_ok,t171024_ok]
  decide +kernel
def t136042 : CertTree := (.conflictDup 1 3 4 6)
theorem t136042_ok : checkTreeNode 12 85 12 [1,3,11,10,8,6,0,9,0,5,2] [] [] t136042 = true := by
  decide +kernel
def t136041 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136041_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,0,9,0,5,2] [11] [] t136041 = true := by
  decide +kernel
def t136040 : CertTree := (.branch false t171019 [(2,t171020),(3,t171021)])
theorem t136040_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,9,10,11,5,2] [] [] t136040 = true := by
  dsimp only [t136040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171019_ok,t171020_ok,t171021_ok]
  decide +kernel
def t136039 : CertTree := (.conflictDup 3 5 6 8)
theorem t136039_ok : checkTreeNode 12 85 12 [1,3,0,11,8,6,9,10,0,5,2] [] [] t136039 = true := by
  decide +kernel
def t136038 : CertTree := (.conflictDup 0 3 5 7)
theorem t136038_ok : checkTreeNode 12 85 12 [1,3,11,0,8,6,9,10,0,5,2] [] [] t136038 = true := by
  decide +kernel
def t136037 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t136037_ok : checkTreeNode 12 85 12 [1,3,0,0,8,6,9,10,0,5,2] [11] [] t136037 = true := by
  decide +kernel
def t136036 : CertTree := (.conflictDup 3 5 8 11)
theorem t136036_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,9,0,11,5,2] [] [] t136036 = true := by
  decide +kernel
def t136035 : CertTree := (.branch false t171016 [(2,t171017),(8,t171018)])
theorem t136035_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,9,11,0,5,2] [] [] t136035 = true := by
  dsimp only [t136035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171016_ok,t171017_ok,t171018_ok]
  decide +kernel
def t136034 : CertTree := (.conflictDup 0 3 5 7)
theorem t136034_ok : checkTreeNode 12 85 12 [1,3,11,10,8,6,9,0,0,5,2] [] [] t136034 = true := by
  decide +kernel
def t136033 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136033_ok : checkTreeNode 12 85 12 [1,3,0,10,8,6,9,0,0,5,2] [11] [] t136033 = true := by
  decide +kernel
def t136032 : CertTree := (.branch false t171013 [(2,t171014),(6,t171015)])
theorem t136032_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,0,10,11,5,2] [] [] t136032 = true := by
  dsimp only [t136032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171013_ok,t171014_ok,t171015_ok]
  decide +kernel
def t136031 : CertTree := (.conflictDup 3 5 5 7)
theorem t136031_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,11,10,0,5,2] [] [] t136031 = true := by
  decide +kernel
def t136030 : CertTree := (.conflictDup 1 3 4 6)
theorem t136030_ok : checkTreeNode 12 85 12 [1,3,11,9,8,6,0,10,0,5,2] [] [] t136030 = true := by
  decide +kernel
def t136029 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136029_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,0,10,0,5,2] [11] [] t136029 = true := by
  decide +kernel
def t136028 : CertTree := (.conflictDup 5 7 8 10)
theorem t136028_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,10,0,11,5,2] [] [] t136028 = true := by
  decide +kernel
def t136027 : CertTree := (.branch false t171010 [(2,t171011),(8,t171012)])
theorem t136027_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,10,11,0,5,2] [] [] t136027 = true := by
  dsimp only [t136027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171010_ok,t171011_ok,t171012_ok]
  decide +kernel
def t136026 : CertTree := (.conflictDup 0 4 4 7)
theorem t136026_ok : checkTreeNode 12 85 12 [1,3,11,9,8,6,10,0,0,5,2] [] [] t136026 = true := by
  decide +kernel
def t136025 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t136025_ok : checkTreeNode 12 85 12 [1,3,0,9,8,6,10,0,0,5,2] [11] [] t136025 = true := by
  decide +kernel
def t136024 : CertTree := (.branch false t171007 [(2,t171008),(4,t171009)])
theorem t136024_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,11,10,9,5,2] [] [] t136024 = true := by
  dsimp only [t136024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171007_ok,t171008_ok,t171009_ok]
  decide +kernel
def t136023 : CertTree := (.conflictDup 3 5 7 9)
theorem t136023_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,0,10,9,5,2] [] [] t136023 = true := by
  decide +kernel
def t136022 : CertTree := (.conflictDup 1 3 8 10)
theorem t136022_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,0,10,9,5,2] [] [] t136022 = true := by
  decide +kernel
def t136021 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136021_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,0,10,9,5,2] [11] [] t136021 = true := by
  decide +kernel
def t136020 : CertTree := (.conflictDup 5 7 8 11)
theorem t136020_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,11,9,10,5,2] [] [] t136020 = true := by
  decide +kernel
def t136019 : CertTree := (.conflictDup 4 6 8 11)
theorem t136019_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,0,9,10,5,2] [] [] t136019 = true := by
  decide +kernel
def t136018 : CertTree := (.conflictDup 0 3 8 10)
theorem t136018_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,0,9,10,5,2] [] [] t136018 = true := by
  decide +kernel
def t136017 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t136017_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,0,9,10,5,2] [11] [] t136017 = true := by
  decide +kernel
def t136016 : CertTree := (.conflictDup 5 7 8 10)
theorem t136016_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,9,11,5,2] [] [] t136016 = true := by
  decide +kernel
def t136015 : CertTree := (.conflictDup 3 5 6 8)
theorem t136015_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,10,9,0,5,2] [] [] t136015 = true := by
  decide +kernel
def t136014 : CertTree := (.conflictDup 2 4 6 8)
theorem t136014_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,10,9,0,5,2] [] [] t136014 = true := by
  decide +kernel
def t136013 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136013_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,10,9,0,5,2] [11] [] t136013 = true := by
  decide +kernel
def t136012 : CertTree := (.conflictDup 3 5 8 11)
theorem t136012_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,9,11,5,2] [] [] t136012 = true := by
  decide +kernel
def t136011 : CertTree := (.branch false t171004 [(2,t171005),(8,t171006)])
theorem t136011_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,11,9,0,5,2] [] [] t136011 = true := by
  dsimp only [t136011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171004_ok,t171005_ok,t171006_ok]
  decide +kernel
def t136010 : CertTree := (.branch false t171001 [(6,t171002),(8,t171003)])
theorem t136010_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,0,9,0,5,2] [] [] t136010 = true := by
  dsimp only [t136010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171001_ok,t171002_ok,t171003_ok]
  decide +kernel
def t136009 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t136009_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,0,9,0,5,2] [11] [] t136009 = true := by
  decide +kernel
def t136008 : CertTree := (.conflictDup 2 4 8 11)
theorem t136008_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,0,9,11,5,2] [] [] t136008 = true := by
  decide +kernel
def t136007 : CertTree := (.branch false t170998 [(4,t170999),(8,t171000)])
theorem t136007_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,11,9,0,5,2] [] [] t136007 = true := by
  dsimp only [t136007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170998_ok,t170999_ok,t171000_ok]
  decide +kernel
def t136006 : CertTree := (.branch false t170995 [(6,t170996),(8,t170997)])
theorem t136006_ok : checkTreeNode 12 85 12 [1,3,10,8,11,6,0,9,0,5,2] [] [] t136006 = true := by
  dsimp only [t136006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170995_ok,t170996_ok,t170997_ok]
  decide +kernel
def t136005 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t136005_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,0,9,0,5,2] [11] [] t136005 = true := by
  decide +kernel
def t136004 : CertTree := (.branch false t170992 [(2,t170993),(4,t170994)])
theorem t136004_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,9,10,11,5,2] [] [] t136004 = true := by
  dsimp only [t136004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170992_ok,t170993_ok,t170994_ok]
  decide +kernel
def t136003 : CertTree := (.conflictDup 3 5 6 8)
theorem t136003_ok : checkTreeNode 12 85 12 [1,3,0,8,11,6,9,10,0,5,2] [] [] t136003 = true := by
  decide +kernel
def t136002 : CertTree := (.conflictDup 2 4 6 8)
theorem t136002_ok : checkTreeNode 12 85 12 [1,3,11,8,0,6,9,10,0,5,2] [] [] t136002 = true := by
  decide +kernel
def t136001 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t136001_ok : checkTreeNode 12 85 12 [1,3,0,8,0,6,9,10,0,5,2] [11] [] t136001 = true := by
  decide +kernel
def t136000 : CertTree := (.conflictDup 3 5 8 11)
theorem t136000_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,9,0,11,5,2] [] [] t136000 = true := by
  decide +kernel
def t135999 : CertTree := (.branch false t170989 [(2,t170990),(8,t170991)])
theorem t135999_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,9,11,0,5,2] [] [] t135999 = true := by
  dsimp only [t135999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170989_ok,t170990_ok,t170991_ok]
  decide +kernel
def t135998 : CertTree := (.conflictDup 0 3 5 7)
theorem t135998_ok : checkTreeNode 12 85 12 [1,3,11,8,10,6,9,0,0,5,2] [] [] t135998 = true := by
  decide +kernel
def t135997 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135997_ok : checkTreeNode 12 85 12 [1,3,0,8,10,6,9,0,0,5,2] [11] [] t135997 = true := by
  decide +kernel
def t135996 : CertTree := (.conflictDup 2 4 8 11)
theorem t135996_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,9,0,11,5,2] [] [] t135996 = true := by
  decide +kernel
def t135995 : CertTree := (.branch false t170986 [(4,t170987),(8,t170988)])
theorem t135995_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,9,11,0,5,2] [] [] t135995 = true := by
  dsimp only [t135995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170986_ok,t170987_ok,t170988_ok]
  decide +kernel
def t135994 : CertTree := (.branch false t170983 [(7,t170984),(8,t170985)])
theorem t135994_ok : checkTreeNode 12 85 12 [1,3,10,8,11,6,9,0,0,5,2] [] [] t135994 = true := by
  dsimp only [t135994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170983_ok,t170984_ok,t170985_ok]
  decide +kernel
def t135993 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t135993_ok : checkTreeNode 12 85 12 [1,3,10,8,0,6,9,0,0,5,2] [11] [] t135993 = true := by
  decide +kernel
def t135992 : CertTree := (.branch false t170980 [(2,t170981),(6,t170982)])
theorem t135992_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,0,10,11,5,2] [] [] t135992 = true := by
  dsimp only [t135992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170980_ok,t170981_ok,t170982_ok]
  decide +kernel
def t135991 : CertTree := (.conflictDup 3 5 5 7)
theorem t135991_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,11,10,0,5,2] [] [] t135991 = true := by
  decide +kernel
def t135990 : CertTree := (.conflictDup 0 3 4 6)
theorem t135990_ok : checkTreeNode 12 85 12 [1,3,11,8,9,6,0,10,0,5,2] [] [] t135990 = true := by
  decide +kernel
def t135989 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t135989_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,0,10,0,5,2] [11] [] t135989 = true := by
  decide +kernel
def t135988 : CertTree := (.conflictDup 5 7 8 10)
theorem t135988_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,10,0,11,5,2] [] [] t135988 = true := by
  decide +kernel
def t135987 : CertTree := (.branch false t170977 [(2,t170978),(8,t170979)])
theorem t135987_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,10,11,0,5,2] [] [] t135987 = true := by
  dsimp only [t135987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170977_ok,t170978_ok,t170979_ok]
  decide +kernel
def t135986 : CertTree := (.conflictDup 0 3 4 6)
theorem t135986_ok : checkTreeNode 12 85 12 [1,3,11,8,9,6,10,0,0,5,2] [] [] t135986 = true := by
  decide +kernel
def t135985 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t135985_ok : checkTreeNode 12 85 12 [1,3,0,8,9,6,10,0,0,5,2] [11] [] t135985 = true := by
  decide +kernel
def t135984 : CertTree := (.conflictDup 2 4 8 11)
theorem t135984_ok : checkTreeNode 12 85 12 [1,3,10,8,9,6,0,0,11,5,2] [] [] t135984 = true := by
  decide +kernel
def t135983 : CertTree := (.branch false t170974 [(6,t170975),(8,t170976)])
theorem t135983_ok : checkTreeNode 12 85 12 [1,3,10,8,9,6,0,11,0,5,2] [] [] t135983 = true := by
  dsimp only [t135983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170974_ok,t170975_ok,t170976_ok]
  decide +kernel
def t135982 : CertTree := (.conflictDup 3 5 5 7)
theorem t135982_ok : checkTreeNode 12 85 12 [1,3,10,8,9,6,11,0,0,5,2] [] [] t135982 = true := by
  decide +kernel
def t135981 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t135981_ok : checkTreeNode 12 85 12 [1,3,10,8,9,6,0,0,0,5,2] [11] [] t135981 = true := by
  decide +kernel
def t135980 : CertTree := (.conflictDup 0 4 7 9)
theorem t135980_ok : checkTreeNode 12 85 12 [1,3,9,8,0,6,0,10,11,5,2] [] [] t135980 = true := by
  decide +kernel
def t135979 : CertTree := (.conflictDup 0 4 6 8)
theorem t135979_ok : checkTreeNode 12 85 12 [1,3,9,8,0,6,11,10,0,5,2] [] [] t135979 = true := by
  decide +kernel
def t135978 : CertTree := (.conflictDup 2 4 4 6)
theorem t135978_ok : checkTreeNode 12 85 12 [1,3,9,8,11,6,0,10,0,5,2] [] [] t135978 = true := by
  decide +kernel
def t135977 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t135977_ok : checkTreeNode 12 85 12 [1,3,9,8,0,6,0,10,0,5,2] [11] [] t135977 = true := by
  decide +kernel
def t135976 : CertTree := (.conflictDup 4 6 7 9)
theorem t135976_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,10,9,8,5,2] [] [] t135976 = true := by
  decide +kernel
def t135975 : CertTree := (.conflictDup 3 5 7 9)
theorem t135975_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,10,9,8,5,2] [] [] t135975 = true := by
  decide +kernel
def t135974 : CertTree := (.conflictDup 0 3 8 11)
theorem t135974_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,10,9,8,5,2] [] [] t135974 = true := by
  decide +kernel
def t135973 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135973_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,10,9,8,5,2] [11] [] t135973 = true := by
  decide +kernel
def t135972 : CertTree := (.branch false t170971 [(2,t170972),(3,t170973)])
theorem t135972_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,11,9,8,5,2] [] [] t135972 = true := by
  dsimp only [t135972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170971_ok,t170972_ok,t170973_ok]
  decide +kernel
def t135971 : CertTree := (.conflictDup 3 5 7 9)
theorem t135971_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,0,9,8,5,2] [] [] t135971 = true := by
  decide +kernel
def t135970 : CertTree := (.conflictDup 0 3 8 11)
theorem t135970_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,0,9,8,5,2] [] [] t135970 = true := by
  decide +kernel
def t135969 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t135969_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,0,9,8,5,2] [11] [] t135969 = true := by
  decide +kernel
def t135968 : CertTree := (.branch false t170968 [(2,t170969),(5,t170970)])
theorem t135968_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,11,9,8,5,2] [] [] t135968 = true := by
  dsimp only [t135968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170968_ok,t170969_ok,t170970_ok]
  decide +kernel
def t135967 : CertTree := (.conflictDup 4 6 7 9)
theorem t135967_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,0,9,8,5,2] [] [] t135967 = true := by
  decide +kernel
def t135966 : CertTree := (.conflictDup 0 3 8 11)
theorem t135966_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,0,9,8,5,2] [] [] t135966 = true := by
  decide +kernel
def t135965 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135965_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,0,9,8,5,2] [11] [] t135965 = true := by
  decide +kernel
def t135964 : CertTree := (.branch false t170965 [(2,t170966),(3,t170967)])
theorem t135964_ok : checkTreeNode 12 85 12 [1,3,0,0,6,11,9,10,8,5,2] [] [] t135964 = true := by
  dsimp only [t135964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170965_ok,t170966_ok,t170967_ok]
  decide +kernel
def t135963 : CertTree := (.branch false t170962 [(2,t170963),(5,t170964)])
theorem t135963_ok : checkTreeNode 12 85 12 [1,3,0,11,6,0,9,10,8,5,2] [] [] t135963 = true := by
  dsimp only [t135963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170962_ok,t170963_ok,t170964_ok]
  decide +kernel
def t135962 : CertTree := (.conflictDup 0 3 8 11)
theorem t135962_ok : checkTreeNode 12 85 12 [1,3,11,0,6,0,9,10,8,5,2] [] [] t135962 = true := by
  decide +kernel
def t135961 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135961_ok : checkTreeNode 12 85 12 [1,3,0,0,6,0,9,10,8,5,2] [11] [] t135961 = true := by
  decide +kernel
def t135960 : CertTree := (.conflictDup 5 7 7 9)
theorem t135960_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,9,11,8,5,2] [] [] t135960 = true := by
  decide +kernel
def t135959 : CertTree := (.branch false t170959 [(2,t170960),(7,t170961)])
theorem t135959_ok : checkTreeNode 12 85 12 [1,3,0,11,6,10,9,0,8,5,2] [] [] t135959 = true := by
  dsimp only [t135959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170959_ok,t170960_ok,t170961_ok]
  decide +kernel
def t135958 : CertTree := (.conflictDup 0 3 8 11)
theorem t135958_ok : checkTreeNode 12 85 12 [1,3,11,0,6,10,9,0,8,5,2] [] [] t135958 = true := by
  decide +kernel
def t135957 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t135957_ok : checkTreeNode 12 85 12 [1,3,0,0,6,10,9,0,8,5,2] [11] [] t135957 = true := by
  decide +kernel
def t135956 : CertTree := (.branch false t170956 [(2,t170957),(5,t170958)])
theorem t135956_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,9,11,8,5,2] [] [] t135956 = true := by
  dsimp only [t135956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170956_ok,t170957_ok,t170958_ok]
  decide +kernel
def t135955 : CertTree := (.branch false t170953 [(2,t170954),(7,t170955)])
theorem t135955_ok : checkTreeNode 12 85 12 [1,3,0,10,6,11,9,0,8,5,2] [] [] t135955 = true := by
  dsimp only [t135955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170953_ok,t170954_ok,t170955_ok]
  decide +kernel
def t135954 : CertTree := (.conflictDup 0 3 8 11)
theorem t135954_ok : checkTreeNode 12 85 12 [1,3,11,10,6,0,9,0,8,5,2] [] [] t135954 = true := by
  decide +kernel
def t135953 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t135953_ok : checkTreeNode 12 85 12 [1,3,0,10,6,0,9,0,8,5,2] [11] [] t135953 = true := by
  decide +kernel
def t97748 : CertTree := (.conflictDup 6 8 8 11)
theorem t97748_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,9,10,5,2] [] [] t97748 = true := by
  decide +kernel
def t97747 : CertTree := (.branch false t136077 [(2,t136078),(3,t136079),(8,t136080)])
theorem t97747_ok : checkTreeNode 12 85 11 [1,3,0,0,10,6,8,9,0,5,2] [] [] t97747 = true := by
  dsimp only [t97747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136077_ok,t136078_ok,t136079_ok,t136080_ok]
  decide +kernel
def t97746 : CertTree := (.branch false t136073 [(2,t136074),(4,t136075),(8,t136076)])
theorem t97746_ok : checkTreeNode 12 85 11 [1,3,0,10,0,6,8,9,0,5,2] [] [] t97746 = true := by
  dsimp only [t97746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136073_ok,t136074_ok,t136075_ok,t136076_ok]
  decide +kernel
def t97745 : CertTree := (.conflictDup 0 3 5 7)
theorem t97745_ok : checkTreeNode 12 85 11 [1,3,10,0,0,6,8,9,0,5,2] [] [] t97745 = true := by
  decide +kernel
def t97744 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t97744_ok : checkTreeNode 12 85 11 [1,3,0,0,0,6,8,9,0,5,2] [10] [] t97744 = true := by
  decide +kernel
def t97743 : CertTree := (.conflictDup 4 6 8 10)
theorem t97743_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,8,0,10,5,2] [] [] t97743 = true := by
  decide +kernel
def t97742 : CertTree := (.branch false t136069 [(2,t136070),(3,t136071),(8,t136072)])
theorem t97742_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,8,10,0,5,2] [] [] t97742 = true := by
  dsimp only [t97742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136069_ok,t136070_ok,t136071_ok,t136072_ok]
  decide +kernel
def t97741 : CertTree := (.branch false t136065 [(2,t136066),(7,t136067),(8,t136068)])
theorem t97741_ok : checkTreeNode 12 85 11 [1,3,0,10,9,6,8,0,0,5,2] [] [] t97741 = true := by
  dsimp only [t97741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136065_ok,t136066_ok,t136067_ok,t136068_ok]
  decide +kernel
def t97740 : CertTree := (.conflictDup 0 3 5 7)
theorem t97740_ok : checkTreeNode 12 85 11 [1,3,10,0,9,6,8,0,0,5,2] [] [] t97740 = true := by
  decide +kernel
def t97739 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97739_ok : checkTreeNode 12 85 11 [1,3,0,0,9,6,8,0,0,5,2] [10] [] t97739 = true := by
  decide +kernel
def t97738 : CertTree := (.branch false t136061 [(2,t136062),(4,t136063),(7,t136064)])
theorem t97738_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,8,0,10,5,2] [] [] t97738 = true := by
  dsimp only [t97738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136061_ok,t136062_ok,t136063_ok,t136064_ok]
  decide +kernel
def t97737 : CertTree := (.branch false t136057 [(2,t136058),(4,t136059),(8,t136060)])
theorem t97737_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,8,10,0,5,2] [] [] t97737 = true := by
  dsimp only [t97737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136057_ok,t136058_ok,t136059_ok,t136060_ok]
  decide +kernel
def t97736 : CertTree := (.branch false t136053 [(2,t136054),(7,t136055),(8,t136056)])
theorem t97736_ok : checkTreeNode 12 85 11 [1,3,0,9,10,6,8,0,0,5,2] [] [] t97736 = true := by
  dsimp only [t97736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136053_ok,t136054_ok,t136055_ok,t136056_ok]
  decide +kernel
def t97735 : CertTree := (.conflictDup 0 3 5 7)
theorem t97735_ok : checkTreeNode 12 85 11 [1,3,10,9,0,6,8,0,0,5,2] [] [] t97735 = true := by
  decide +kernel
def t97734 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97734_ok : checkTreeNode 12 85 11 [1,3,0,9,0,6,8,0,0,5,2] [10] [] t97734 = true := by
  decide +kernel
def t97733 : CertTree := (.branch false t136049 [(2,t136050),(3,t136051),(6,t136052)])
theorem t97733_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,9,10,5,2] [] [] t97733 = true := by
  dsimp only [t97733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136049_ok,t136050_ok,t136051_ok,t136052_ok]
  decide +kernel
def t97732 : CertTree := (.branch false t136045 [(2,t136046),(3,t136047),(8,t136048)])
theorem t97732_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,10,9,0,5,2] [] [] t97732 = true := by
  dsimp only [t97732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136045_ok,t136046_ok,t136047_ok,t136048_ok]
  decide +kernel
def t97731 : CertTree := (.branch false t136041 [(2,t136042),(6,t136043),(8,t136044)])
theorem t97731_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,0,9,0,5,2] [] [] t97731 = true := by
  dsimp only [t97731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136041_ok,t136042_ok,t136043_ok,t136044_ok]
  decide +kernel
def t97730 : CertTree := (.conflictDup 0 3 4 6)
theorem t97730_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,0,9,0,5,2] [] [] t97730 = true := by
  decide +kernel
def t97729 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97729_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,0,9,0,5,2] [10] [] t97729 = true := by
  decide +kernel
def t97728 : CertTree := (.conflictDup 5 7 8 10)
theorem t97728_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,9,0,10,5,2] [] [] t97728 = true := by
  decide +kernel
def t97727 : CertTree := (.branch false t136037 [(2,t136038),(3,t136039),(8,t136040)])
theorem t97727_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,9,10,0,5,2] [] [] t97727 = true := by
  dsimp only [t97727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136037_ok,t136038_ok,t136039_ok,t136040_ok]
  decide +kernel
def t97726 : CertTree := (.branch false t136033 [(2,t136034),(7,t136035),(8,t136036)])
theorem t97726_ok : checkTreeNode 12 85 11 [1,3,0,10,8,6,9,0,0,5,2] [] [] t97726 = true := by
  dsimp only [t97726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136033_ok,t136034_ok,t136035_ok,t136036_ok]
  decide +kernel
def t97725 : CertTree := (.conflictDup 0 3 4 6)
theorem t97725_ok : checkTreeNode 12 85 11 [1,3,10,0,8,6,9,0,0,5,2] [] [] t97725 = true := by
  decide +kernel
def t97724 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t97724_ok : checkTreeNode 12 85 11 [1,3,0,0,8,6,9,0,0,5,2] [10] [] t97724 = true := by
  decide +kernel
def t97723 : CertTree := (.conflictDup 3 5 8 11)
theorem t97723_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,0,10,5,2] [] [] t97723 = true := by
  decide +kernel
def t97722 : CertTree := (.branch false t136029 [(2,t136030),(6,t136031),(8,t136032)])
theorem t97722_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,10,0,5,2] [] [] t97722 = true := by
  dsimp only [t97722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136029_ok,t136030_ok,t136031_ok,t136032_ok]
  decide +kernel
def t97721 : CertTree := (.branch false t136025 [(2,t136026),(7,t136027),(8,t136028)])
theorem t97721_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,10,0,0,5,2] [] [] t97721 = true := by
  dsimp only [t97721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136025_ok,t136026_ok,t136027_ok,t136028_ok]
  decide +kernel
def t97720 : CertTree := (.conflictDup 0 3 4 6)
theorem t97720_ok : checkTreeNode 12 85 11 [1,3,10,9,8,6,0,0,0,5,2] [] [] t97720 = true := by
  decide +kernel
def t97719 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97719_ok : checkTreeNode 12 85 11 [1,3,0,9,8,6,0,0,0,5,2] [10] [] t97719 = true := by
  decide +kernel
def t97718 : CertTree := (.branch false t136021 [(2,t136022),(4,t136023),(6,t136024)])
theorem t97718_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,10,9,5,2] [] [] t97718 = true := by
  dsimp only [t97718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136021_ok,t136022_ok,t136023_ok,t136024_ok]
  decide +kernel
def t97717 : CertTree := (.conflictDup 5 7 8 11)
theorem t97717_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,0,9,5,2] [] [] t97717 = true := by
  decide +kernel
def t97716 : CertTree := (.conflictDup 4 6 8 11)
theorem t97716_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,0,9,5,2] [] [] t97716 = true := by
  decide +kernel
def t97715 : CertTree := (.conflictDup 0 3 8 10)
theorem t97715_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,0,9,5,2] [] [] t97715 = true := by
  decide +kernel
def t97714 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t97714_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,0,9,5,2] [10] [] t97714 = true := by
  decide +kernel
def t97713 : CertTree := (.branch false t136017 [(2,t136018),(4,t136019),(6,t136020)])
theorem t97713_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,9,10,5,2] [] [] t97713 = true := by
  dsimp only [t97713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136017_ok,t136018_ok,t136019_ok,t136020_ok]
  decide +kernel
def t97712 : CertTree := (.branch false t136013 [(2,t136014),(4,t136015),(8,t136016)])
theorem t97712_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,10,9,0,5,2] [] [] t97712 = true := by
  dsimp only [t97712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136013_ok,t136014_ok,t136015_ok,t136016_ok]
  decide +kernel
def t97711 : CertTree := (.branch false t136009 [(2,t136010),(6,t136011),(8,t136012)])
theorem t97711_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,0,9,0,5,2] [] [] t97711 = true := by
  dsimp only [t97711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136009_ok,t136010_ok,t136011_ok,t136012_ok]
  decide +kernel
def t97710 : CertTree := (.branch false t136005 [(4,t136006),(6,t136007),(8,t136008)])
theorem t97710_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,0,9,0,5,2] [] [] t97710 = true := by
  dsimp only [t97710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136005_ok,t136006_ok,t136007_ok,t136008_ok]
  decide +kernel
def t97709 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97709_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,0,9,0,5,2] [10] [] t97709 = true := by
  decide +kernel
def t97708 : CertTree := (.conflictDup 5 7 8 10)
theorem t97708_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,0,10,5,2] [] [] t97708 = true := by
  decide +kernel
def t97707 : CertTree := (.branch false t136001 [(2,t136002),(4,t136003),(8,t136004)])
theorem t97707_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,10,0,5,2] [] [] t97707 = true := by
  dsimp only [t97707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136001_ok,t136002_ok,t136003_ok,t136004_ok]
  decide +kernel
def t97706 : CertTree := (.branch false t135997 [(2,t135998),(7,t135999),(8,t136000)])
theorem t97706_ok : checkTreeNode 12 85 11 [1,3,0,8,10,6,9,0,0,5,2] [] [] t97706 = true := by
  dsimp only [t97706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135997_ok,t135998_ok,t135999_ok,t136000_ok]
  decide +kernel
def t97705 : CertTree := (.branch false t135993 [(4,t135994),(7,t135995),(8,t135996)])
theorem t97705_ok : checkTreeNode 12 85 11 [1,3,10,8,0,6,9,0,0,5,2] [] [] t97705 = true := by
  dsimp only [t97705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135993_ok,t135994_ok,t135995_ok,t135996_ok]
  decide +kernel
def t97704 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t97704_ok : checkTreeNode 12 85 11 [1,3,0,8,0,6,9,0,0,5,2] [10] [] t97704 = true := by
  decide +kernel
def t97703 : CertTree := (.conflictDup 3 5 8 11)
theorem t97703_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,0,10,5,2] [] [] t97703 = true := by
  decide +kernel
def t97702 : CertTree := (.branch false t135989 [(2,t135990),(6,t135991),(8,t135992)])
theorem t97702_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,10,0,5,2] [] [] t97702 = true := by
  dsimp only [t97702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135989_ok,t135990_ok,t135991_ok,t135992_ok]
  decide +kernel
def t97701 : CertTree := (.branch false t135985 [(2,t135986),(7,t135987),(8,t135988)])
theorem t97701_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,10,0,0,5,2] [] [] t97701 = true := by
  dsimp only [t97701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135985_ok,t135986_ok,t135987_ok,t135988_ok]
  decide +kernel
def t97700 : CertTree := (.branch false t135981 [(6,t135982),(7,t135983),(8,t135984)])
theorem t97700_ok : checkTreeNode 12 85 11 [1,3,10,8,9,6,0,0,0,5,2] [] [] t97700 = true := by
  dsimp only [t97700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135981_ok,t135982_ok,t135983_ok,t135984_ok]
  decide +kernel
def t97699 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t97699_ok : checkTreeNode 12 85 11 [1,3,0,8,9,6,0,0,0,5,2] [10] [] t97699 = true := by
  decide +kernel
def t97698 : CertTree := (.conflictDup 2 4 8 11)
theorem t97698_ok : checkTreeNode 12 85 11 [1,3,9,8,0,6,0,0,10,5,2] [] [] t97698 = true := by
  decide +kernel
def t97697 : CertTree := (.branch false t135977 [(4,t135978),(6,t135979),(8,t135980)])
theorem t97697_ok : checkTreeNode 12 85 11 [1,3,9,8,0,6,0,10,0,5,2] [] [] t97697 = true := by
  dsimp only [t97697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135977_ok,t135978_ok,t135979_ok,t135980_ok]
  decide +kernel
def t97696 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t97696_ok : checkTreeNode 12 85 11 [1,3,9,8,0,6,10,0,0,5,2] [] [] t97696 = true := by
  decide +kernel
def t97695 : CertTree := (.dual 3 [(1,p 0x2e8a239cc)] [])
theorem t97695_ok : checkTreeNode 12 85 11 [1,3,9,8,10,6,0,0,0,5,2] [] [] t97695 = true := by
  decide +kernel
def t97694 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t97694_ok : checkTreeNode 12 85 11 [1,3,9,8,0,6,0,0,0,5,2] [10] [] t97694 = true := by
  decide +kernel
def t97693 : CertTree := (.branch false t135973 [(2,t135974),(3,t135975),(5,t135976)])
theorem t97693_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,10,9,8,5,2] [] [] t97693 = true := by
  dsimp only [t97693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135973_ok,t135974_ok,t135975_ok,t135976_ok]
  decide +kernel
def t97692 : CertTree := (.branch false t135969 [(2,t135970),(3,t135971),(6,t135972)])
theorem t97692_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,0,9,8,5,2] [] [] t97692 = true := by
  dsimp only [t97692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135969_ok,t135970_ok,t135971_ok,t135972_ok]
  decide +kernel
def t97691 : CertTree := (.branch false t135965 [(2,t135966),(5,t135967),(6,t135968)])
theorem t97691_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,0,9,8,5,2] [] [] t97691 = true := by
  dsimp only [t97691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135965_ok,t135966_ok,t135967_ok,t135968_ok]
  decide +kernel
def t97690 : CertTree := (.conflictDup 1 3 8 10)
theorem t97690_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,0,9,8,5,2] [] [] t97690 = true := by
  decide +kernel
def t97689 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t97689_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,0,9,8,5,2] [10] [] t97689 = true := by
  decide +kernel
def t97688 : CertTree := (.branch false t135961 [(2,t135962),(3,t135963),(5,t135964)])
theorem t97688_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,10,8,5,2] [] [] t97688 = true := by
  dsimp only [t97688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135961_ok,t135962_ok,t135963_ok,t135964_ok]
  decide +kernel
def t97687 : CertTree := (.branch false t135957 [(2,t135958),(3,t135959),(7,t135960)])
theorem t97687_ok : checkTreeNode 12 85 11 [1,3,0,0,6,10,9,0,8,5,2] [] [] t97687 = true := by
  dsimp only [t97687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135957_ok,t135958_ok,t135959_ok,t135960_ok]
  decide +kernel
def t97686 : CertTree := (.branch false t135953 [(2,t135954),(5,t135955),(7,t135956)])
theorem t97686_ok : checkTreeNode 12 85 11 [1,3,0,10,6,0,9,0,8,5,2] [] [] t97686 = true := by
  dsimp only [t97686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135953_ok,t135954_ok,t135955_ok,t135956_ok]
  decide +kernel
def t97685 : CertTree := (.conflictDup 1 3 8 10)
theorem t97685_ok : checkTreeNode 12 85 11 [1,3,10,0,6,0,9,0,8,5,2] [] [] t97685 = true := by
  decide +kernel
def t97684 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t97684_ok : checkTreeNode 12 85 11 [1,3,0,0,6,0,9,0,8,5,2] [10] [] t97684 = true := by
  decide +kernel
def t59965 : CertTree := (.conflictDup 5 7 8 10)
theorem t59965_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,0,9,5,2] [] [] t59965 = true := by
  decide +kernel
def t59964 : CertTree := (.branch false t97744 [(2,t97745),(3,t97746),(4,t97747),(8,t97748)])
theorem t59964_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,9,0,5,2] [] [] t59964 = true := by
  dsimp only [t59964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97744_ok,t97745_ok,t97746_ok,t97747_ok,t97748_ok]
  decide +kernel
def t59963 : CertTree := (.branch false t97739 [(2,t97740),(3,t97741),(7,t97742),(8,t97743)])
theorem t59963_ok : checkTreeNode 12 85 10 [1,3,0,0,9,6,8,0,0,5,2] [] [] t59963 = true := by
  dsimp only [t59963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97739_ok,t97740_ok,t97741_ok,t97742_ok,t97743_ok]
  decide +kernel
def t59962 : CertTree := (.branch false t97734 [(2,t97735),(4,t97736),(7,t97737),(8,t97738)])
theorem t59962_ok : checkTreeNode 12 85 10 [1,3,0,9,0,6,8,0,0,5,2] [] [] t59962 = true := by
  dsimp only [t59962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97734_ok,t97735_ok,t97736_ok,t97737_ok,t97738_ok]
  decide +kernel
def t59961 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t59961_ok : checkTreeNode 12 85 10 [1,3,9,0,0,6,8,0,0,5,2] [] [] t59961 = true := by
  decide +kernel
def t59960 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t59960_ok : checkTreeNode 12 85 10 [1,3,0,0,0,6,8,0,0,5,2] [9] [] t59960 = true := by
  decide +kernel
def t59959 : CertTree := (.conflictDup 4 6 8 10)
theorem t59959_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,0,9,5,2] [] [] t59959 = true := by
  decide +kernel
def t59958 : CertTree := (.branch false t97729 [(2,t97730),(3,t97731),(6,t97732),(8,t97733)])
theorem t59958_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,9,0,5,2] [] [] t59958 = true := by
  dsimp only [t59958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97729_ok,t97730_ok,t97731_ok,t97732_ok,t97733_ok]
  decide +kernel
def t59957 : CertTree := (.branch false t97724 [(2,t97725),(3,t97726),(7,t97727),(8,t97728)])
theorem t59957_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,9,0,0,5,2] [] [] t59957 = true := by
  dsimp only [t59957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97724_ok,t97725_ok,t97726_ok,t97727_ok,t97728_ok]
  decide +kernel
def t59956 : CertTree := (.branch false t97719 [(2,t97720),(6,t97721),(7,t97722),(8,t97723)])
theorem t59956_ok : checkTreeNode 12 85 10 [1,3,0,9,8,6,0,0,0,5,2] [] [] t59956 = true := by
  dsimp only [t59956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97719_ok,t97720_ok,t97721_ok,t97722_ok,t97723_ok]
  decide +kernel
def t59955 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t59955_ok : checkTreeNode 12 85 10 [1,3,9,0,8,6,0,0,0,5,2] [] [] t59955 = true := by
  decide +kernel
def t59954 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t59954_ok : checkTreeNode 12 85 10 [1,3,0,0,8,6,0,0,0,5,2] [9] [] t59954 = true := by
  decide +kernel
def t59953 : CertTree := (.branch false t97714 [(2,t97715),(4,t97716),(6,t97717),(7,t97718)])
theorem t59953_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,0,9,5,2] [] [] t59953 = true := by
  dsimp only [t59953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97714_ok,t97715_ok,t97716_ok,t97717_ok,t97718_ok]
  decide +kernel
def t59952 : CertTree := (.branch false t97709 [(2,t97710),(4,t97711),(6,t97712),(8,t97713)])
theorem t59952_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,9,0,5,2] [] [] t59952 = true := by
  dsimp only [t59952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97709_ok,t97710_ok,t97711_ok,t97712_ok,t97713_ok]
  decide +kernel
def t59951 : CertTree := (.branch false t97704 [(2,t97705),(4,t97706),(7,t97707),(8,t97708)])
theorem t59951_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,9,0,0,5,2] [] [] t59951 = true := by
  dsimp only [t59951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97704_ok,t97705_ok,t97706_ok,t97707_ok,t97708_ok]
  decide +kernel
def t59950 : CertTree := (.branch false t97699 [(2,t97700),(6,t97701),(7,t97702),(8,t97703)])
theorem t59950_ok : checkTreeNode 12 85 10 [1,3,0,8,9,6,0,0,0,5,2] [] [] t59950 = true := by
  dsimp only [t59950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97699_ok,t97700_ok,t97701_ok,t97702_ok,t97703_ok]
  decide +kernel
def t59949 : CertTree := (.branch false t97694 [(4,t97695),(6,t97696),(7,t97697),(8,t97698)])
theorem t59949_ok : checkTreeNode 12 85 10 [1,3,9,8,0,6,0,0,0,5,2] [] [] t59949 = true := by
  dsimp only [t59949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97694_ok,t97695_ok,t97696_ok,t97697_ok,t97698_ok]
  decide +kernel
def t59948 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t59948_ok : checkTreeNode 12 85 10 [1,3,0,8,0,6,0,0,0,5,2] [9] [] t59948 = true := by
  decide +kernel
def t59947 : CertTree := (.branch false t97689 [(2,t97690),(3,t97691),(5,t97692),(6,t97693)])
theorem t59947_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,9,8,5,2] [] [] t59947 = true := by
  dsimp only [t59947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97689_ok,t97690_ok,t97691_ok,t97692_ok,t97693_ok]
  decide +kernel
def t59946 : CertTree := (.branch false t97684 [(2,t97685),(3,t97686),(5,t97687),(7,t97688)])
theorem t59946_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,9,0,8,5,2] [] [] t59946 = true := by
  dsimp only [t59946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97684_ok,t97685_ok,t97686_ok,t97687_ok,t97688_ok]
  decide +kernel
def t59945 : CertTree := (.conflictDup 4 6 8 11)
theorem t59945_ok : checkTreeNode 12 85 10 [1,3,0,0,6,9,0,0,8,5,2] [] [] t59945 = true := by
  decide +kernel
def t59944 : CertTree := (.conflictDup 3 5 8 11)
theorem t59944_ok : checkTreeNode 12 85 10 [1,3,0,9,6,0,0,0,8,5,2] [] [] t59944 = true := by
  decide +kernel
def t59943 : CertTree := (.conflictDup 0 3 8 10)
theorem t59943_ok : checkTreeNode 12 85 10 [1,3,9,0,6,0,0,0,8,5,2] [] [] t59943 = true := by
  decide +kernel
def t59942 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t59942_ok : checkTreeNode 12 85 10 [1,3,0,0,6,0,0,0,8,5,2] [9] [] t59942 = true := by
  decide +kernel
def t31689 : CertTree := (.branch false t59960 [(2,t59961),(3,t59962),(4,t59963),(7,t59964),(8,t59965)])
theorem t31689_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,8,0,0,5,2] [] [] t31689 = true := by
  dsimp only [t31689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59960_ok,t59961_ok,t59962_ok,t59963_ok,t59964_ok,t59965_ok]
  decide +kernel
def t31688 : CertTree := (.branch false t59954 [(2,t59955),(3,t59956),(6,t59957),(7,t59958),(8,t59959)])
theorem t31688_ok : checkTreeNode 12 85 9 [1,3,0,0,8,6,0,0,0,5,2] [] [] t31688 = true := by
  dsimp only [t31688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59954_ok,t59955_ok,t59956_ok,t59957_ok,t59958_ok,t59959_ok]
  decide +kernel
def t31687 : CertTree := (.branch false t59948 [(2,t59949),(4,t59950),(6,t59951),(7,t59952),(8,t59953)])
theorem t31687_ok : checkTreeNode 12 85 9 [1,3,0,8,0,6,0,0,0,5,2] [] [] t31687 = true := by
  dsimp only [t31687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59948_ok,t59949_ok,t59950_ok,t59951_ok,t59952_ok,t59953_ok]
  decide +kernel
def t31686 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t31686_ok : checkTreeNode 12 85 9 [1,3,8,0,0,6,0,0,0,5,2] [] [] t31686 = true := by
  decide +kernel
def t31685 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t31685_ok : checkTreeNode 12 85 9 [1,3,0,0,0,6,0,0,0,5,2] [8] [] t31685 = true := by
  decide +kernel
def t31684 : CertTree := (.branch false t59942 [(2,t59943),(3,t59944),(5,t59945),(6,t59946),(7,t59947)])
theorem t31684_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,0,8,5,2] [] [] t31684 = true := by
  dsimp only [t31684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59942_ok,t59943_ok,t59944_ok,t59945_ok,t59946_ok,t59947_ok]
  decide +kernel
end Pure12L85
