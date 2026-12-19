import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210030 : CertTree := (.conflictDup 1 5 7 11)
theorem t210030_ok : checkTreeNode 12 85 16 [3,1,15,10,8,6,5,12,13,7,2] [] [] t210030 = true := by
  decide +kernel
def t210029 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210029_ok : checkTreeNode 12 85 16 [3,1,0,10,8,6,5,12,13,7,2] [15] [] t210029 = true := by
  decide +kernel
def t207383 : CertTree := (.conflictDup 4 7 8 10)
theorem t207383_ok : checkTreeNode 12 85 15 [3,1,0,12,10,6,5,8,14,7,2] [] [] t207383 = true := by
  decide +kernel
def t207382 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t207382_ok : checkTreeNode 12 85 15 [3,1,14,12,10,6,5,8,0,7,2] [] [] t207382 = true := by
  decide +kernel
def t207381 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207381_ok : checkTreeNode 12 85 15 [3,1,0,12,10,6,5,8,0,7,2] [14] [] t207381 = true := by
  decide +kernel
def t207380 : CertTree := (.conflictDup 4 7 8 11)
theorem t207380_ok : checkTreeNode 12 85 15 [3,1,0,10,12,6,5,8,14,7,2] [] [] t207380 = true := by
  decide +kernel
def t207379 : CertTree := (.conflictDup 0 3 4 6)
theorem t207379_ok : checkTreeNode 12 85 15 [3,1,14,10,12,6,5,8,0,7,2] [] [] t207379 = true := by
  decide +kernel
def t207378 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207378_ok : checkTreeNode 12 85 15 [3,1,0,10,12,6,5,8,0,7,2] [14] [] t207378 = true := by
  decide +kernel
def t207377 : CertTree := (.branch false t210029 [(2,t210030)])
theorem t207377_ok : checkTreeNode 12 85 15 [3,1,0,10,8,6,5,12,13,7,2] [] [] t207377 = true := by
  dsimp only [t207377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210029_ok,t210030_ok]
  decide +kernel
def t207376 : CertTree := (.conflictDup 6 8 8 11)
theorem t207376_ok : checkTreeNode 12 85 15 [3,1,12,8,0,6,5,14,10,7,2] [] [] t207376 = true := by
  decide +kernel
def t207375 : CertTree := (.conflictDup 2 4 4 6)
theorem t207375_ok : checkTreeNode 12 85 15 [3,1,12,8,14,6,5,0,10,7,2] [] [] t207375 = true := by
  decide +kernel
def t207374 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t207374_ok : checkTreeNode 12 85 15 [3,1,12,8,0,6,5,0,10,7,2] [14] [] t207374 = true := by
  decide +kernel
def t207373 : CertTree := (.conflictDup 2 4 8 11)
theorem t207373_ok : checkTreeNode 12 85 15 [3,1,14,8,10,6,5,12,13,7,2] [] [] t207373 = true := by
  decide +kernel
def t207372 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207372_ok : checkTreeNode 12 85 15 [3,1,0,8,10,6,5,12,13,7,2] [14] [] t207372 = true := by
  decide +kernel
def t207371 : CertTree := (.conflictDup 3 5 8 10)
theorem t207371_ok : checkTreeNode 12 85 15 [3,1,0,13,9,6,5,7,14,8,2] [] [] t207371 = true := by
  decide +kernel
def t207370 : CertTree := (.conflictDup 0 3 5 8)
theorem t207370_ok : checkTreeNode 12 85 15 [3,1,14,13,9,6,5,7,0,8,2] [] [] t207370 = true := by
  decide +kernel
def t207369 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207369_ok : checkTreeNode 12 85 15 [3,1,0,13,9,6,5,7,0,8,2] [14] [] t207369 = true := by
  decide +kernel
def t207368 : CertTree := (.conflictDup 3 5 8 11)
theorem t207368_ok : checkTreeNode 12 85 15 [3,1,0,9,14,6,5,7,13,8,2] [] [] t207368 = true := by
  decide +kernel
def t207367 : CertTree := (.conflictDup 2 4 8 11)
theorem t207367_ok : checkTreeNode 12 85 15 [3,1,14,9,0,6,5,7,13,8,2] [] [] t207367 = true := by
  decide +kernel
def t207366 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t207366_ok : checkTreeNode 12 85 15 [3,1,0,9,0,6,5,7,13,8,2] [14] [] t207366 = true := by
  decide +kernel
def t207365 : CertTree := (.conflictDup 4 7 8 11)
theorem t207365_ok : checkTreeNode 12 85 15 [3,1,0,9,13,6,5,7,14,8,2] [] [] t207365 = true := by
  decide +kernel
def t207364 : CertTree := (.conflictDup 0 3 5 8)
theorem t207364_ok : checkTreeNode 12 85 15 [3,1,14,9,13,6,5,7,0,8,2] [] [] t207364 = true := by
  decide +kernel
def t207363 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207363_ok : checkTreeNode 12 85 15 [3,1,0,9,13,6,5,7,0,8,2] [14] [] t207363 = true := by
  decide +kernel
def t207362 : CertTree := (.conflictDup 3 6 8 10)
theorem t207362_ok : checkTreeNode 12 85 15 [3,1,0,9,7,6,5,12,14,8,2] [] [] t207362 = true := by
  decide +kernel
def t207361 : CertTree := (.conflictDup 2 4 5 8)
theorem t207361_ok : checkTreeNode 12 85 15 [3,1,14,9,7,6,5,12,0,8,2] [] [] t207361 = true := by
  decide +kernel
def t207360 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207360_ok : checkTreeNode 12 85 15 [3,1,0,9,7,6,5,12,0,8,2] [14] [] t207360 = true := by
  decide +kernel
def t200005 : CertTree := (.conflictDup 3 6 7 10)
theorem t200005_ok : checkTreeNode 12 85 14 [3,1,0,12,10,6,5,13,8,7,2] [] [] t200005 = true := by
  decide +kernel
def t200004 : CertTree := (.conflictDup 0 3 8 11)
theorem t200004_ok : checkTreeNode 12 85 14 [3,1,13,12,10,6,5,0,8,7,2] [] [] t200004 = true := by
  decide +kernel
def t200003 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200003_ok : checkTreeNode 12 85 14 [3,1,0,12,10,6,5,0,8,7,2] [13] [] t200003 = true := by
  decide +kernel
def t200002 : CertTree := (.conflictDup 3 6 7 10)
theorem t200002_ok : checkTreeNode 12 85 14 [3,1,0,10,12,6,5,13,8,7,2] [] [] t200002 = true := by
  decide +kernel
def t200001 : CertTree := (.conflictDup 0 3 8 11)
theorem t200001_ok : checkTreeNode 12 85 14 [3,1,13,10,12,6,5,0,8,7,2] [] [] t200001 = true := by
  decide +kernel
def t200000 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200000_ok : checkTreeNode 12 85 14 [3,1,0,10,12,6,5,0,8,7,2] [13] [] t200000 = true := by
  decide +kernel
def t199999 : CertTree := (.branch false t207381 [(2,t207382),(8,t207383)])
theorem t199999_ok : checkTreeNode 12 85 14 [3,1,0,12,10,6,5,8,0,7,2] [] [] t199999 = true := by
  dsimp only [t199999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207381_ok,t207382_ok,t207383_ok]
  decide +kernel
def t199998 : CertTree := (.branch false t207378 [(2,t207379),(8,t207380)])
theorem t199998_ok : checkTreeNode 12 85 14 [3,1,0,10,12,6,5,8,0,7,2] [] [] t199998 = true := by
  dsimp only [t199998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207378_ok,t207379_ok,t207380_ok]
  decide +kernel
def t199997 : CertTree := (.conflictDup 3 5 8 10)
theorem t199997_ok : checkTreeNode 12 85 14 [3,1,0,12,8,6,5,10,13,7,2] [] [] t199997 = true := by
  decide +kernel
def t199996 : CertTree := (.conflictDup 0 4 4 8)
theorem t199996_ok : checkTreeNode 12 85 14 [3,1,13,12,8,6,5,10,0,7,2] [] [] t199996 = true := by
  decide +kernel
def t199995 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199995_ok : checkTreeNode 12 85 14 [3,1,0,12,8,6,5,10,0,7,2] [13] [] t199995 = true := by
  decide +kernel
def t199994 : CertTree := (.advance 4 6 t207377)
theorem t199994_ok : checkTreeNode 12 85 14 [3,1,0,10,8,6,5,12,13,7,2] [] [] t199994 = true := by
  dsimp only [t199994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207377_ok]
  decide +kernel
def t199993 : CertTree := (.conflictDup 0 3 6 8)
theorem t199993_ok : checkTreeNode 12 85 14 [3,1,13,10,8,6,5,12,0,7,2] [] [] t199993 = true := by
  decide +kernel
def t199992 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199992_ok : checkTreeNode 12 85 14 [3,1,0,10,8,6,5,12,0,7,2] [13] [] t199992 = true := by
  decide +kernel
def t199991 : CertTree := (.conflictDup 4 7 7 9)
theorem t199991_ok : checkTreeNode 12 85 14 [3,1,0,8,12,6,5,13,10,7,2] [] [] t199991 = true := by
  decide +kernel
def t199990 : CertTree := (.conflictDup 0 3 8 10)
theorem t199990_ok : checkTreeNode 12 85 14 [3,1,13,8,12,6,5,0,10,7,2] [] [] t199990 = true := by
  decide +kernel
def t199989 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199989_ok : checkTreeNode 12 85 14 [3,1,0,8,12,6,5,0,10,7,2] [13] [] t199989 = true := by
  decide +kernel
def t199988 : CertTree := (.branch false t207374 [(4,t207375),(7,t207376)])
theorem t199988_ok : checkTreeNode 12 85 14 [3,1,12,8,0,6,5,0,10,7,2] [] [] t199988 = true := by
  dsimp only [t199988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207374_ok,t207375_ok,t207376_ok]
  decide +kernel
def t199987 : CertTree := (.conflictDup 3 5 8 10)
theorem t199987_ok : checkTreeNode 12 85 14 [3,1,0,8,12,6,5,10,13,7,2] [] [] t199987 = true := by
  decide +kernel
def t199986 : CertTree := (.conflictDup 2 4 5 8)
theorem t199986_ok : checkTreeNode 12 85 14 [3,1,13,8,12,6,5,10,0,7,2] [] [] t199986 = true := by
  decide +kernel
def t199985 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199985_ok : checkTreeNode 12 85 14 [3,1,0,8,12,6,5,10,0,7,2] [13] [] t199985 = true := by
  decide +kernel
def t199984 : CertTree := (.branch false t207372 [(2,t207373)])
theorem t199984_ok : checkTreeNode 12 85 14 [3,1,0,8,10,6,5,12,13,7,2] [] [] t199984 = true := by
  dsimp only [t199984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207372_ok,t207373_ok]
  decide +kernel
def t199983 : CertTree := (.conflictDup 0 3 6 8)
theorem t199983_ok : checkTreeNode 12 85 14 [3,1,13,8,10,6,5,12,0,7,2] [] [] t199983 = true := by
  decide +kernel
def t199982 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199982_ok : checkTreeNode 12 85 14 [3,1,0,8,10,6,5,12,0,7,2] [13] [] t199982 = true := by
  decide +kernel
def t199981 : CertTree := (.conflictDup 4 6 6 8)
theorem t199981_ok : checkTreeNode 12 85 14 [3,1,0,9,12,6,5,13,7,8,2] [] [] t199981 = true := by
  decide +kernel
def t199980 : CertTree := (.conflictDup 0 3 8 11)
theorem t199980_ok : checkTreeNode 12 85 14 [3,1,13,9,12,6,5,0,7,8,2] [] [] t199980 = true := by
  decide +kernel
def t199979 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199979_ok : checkTreeNode 12 85 14 [3,1,0,9,12,6,5,0,7,8,2] [13] [] t199979 = true := by
  decide +kernel
def t199978 : CertTree := (.conflictDup 4 7 7 9)
theorem t199978_ok : checkTreeNode 12 85 14 [3,1,0,0,9,6,5,7,13,8,2] [] [] t199978 = true := by
  decide +kernel
def t199977 : CertTree := (.branch false t207369 [(2,t207370),(8,t207371)])
theorem t199977_ok : checkTreeNode 12 85 14 [3,1,0,13,9,6,5,7,0,8,2] [] [] t199977 = true := by
  dsimp only [t199977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207369_ok,t207370_ok,t207371_ok]
  decide +kernel
def t199976 : CertTree := (.dual 10000 [(3333,p 0x5494a02108),(6667,p 0x2108)] [])
theorem t199976_ok : checkTreeNode 12 85 14 [3,1,13,0,9,6,5,7,0,8,2] [] [] t199976 = true := by
  decide +kernel
def t199975 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t199975_ok : checkTreeNode 12 85 14 [3,1,0,0,9,6,5,7,0,8,2] [13] [] t199975 = true := by
  decide +kernel
def t199974 : CertTree := (.branch false t207366 [(2,t207367),(4,t207368)])
theorem t199974_ok : checkTreeNode 12 85 14 [3,1,0,9,0,6,5,7,13,8,2] [] [] t199974 = true := by
  dsimp only [t199974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207366_ok,t207367_ok,t207368_ok]
  decide +kernel
def t199973 : CertTree := (.branch false t207363 [(2,t207364),(8,t207365)])
theorem t199973_ok : checkTreeNode 12 85 14 [3,1,0,9,13,6,5,7,0,8,2] [] [] t199973 = true := by
  dsimp only [t199973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207363_ok,t207364_ok,t207365_ok]
  decide +kernel
def t199972 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t199972_ok : checkTreeNode 12 85 14 [3,1,13,9,0,6,5,7,0,8,2] [] [] t199972 = true := by
  decide +kernel
def t199971 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t199971_ok : checkTreeNode 12 85 14 [3,1,0,9,0,6,5,7,0,8,2] [13] [] t199971 = true := by
  decide +kernel
def t199970 : CertTree := (.branch false t207360 [(2,t207361),(8,t207362)])
theorem t199970_ok : checkTreeNode 12 85 14 [3,1,0,9,7,6,5,12,0,8,2] [] [] t199970 = true := by
  dsimp only [t199970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207360_ok,t207361_ok,t207362_ok]
  decide +kernel
def t199969 : CertTree := (.conflictDup 4 7 8 11)
theorem t199969_ok : checkTreeNode 12 85 14 [3,1,0,7,12,6,5,9,13,8,2] [] [] t199969 = true := by
  decide +kernel
def t199968 : CertTree := (.conflictDup 1 3 6 8)
theorem t199968_ok : checkTreeNode 12 85 14 [3,1,13,7,12,6,5,9,0,8,2] [] [] t199968 = true := by
  decide +kernel
def t199967 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199967_ok : checkTreeNode 12 85 14 [3,1,0,7,12,6,5,9,0,8,2] [13] [] t199967 = true := by
  decide +kernel
def t199966 : CertTree := (.conflictDup 5 8 8 11)
theorem t199966_ok : checkTreeNode 12 85 14 [3,1,0,7,9,6,5,12,13,8,2] [] [] t199966 = true := by
  decide +kernel
def t199965 : CertTree := (.conflictDup 0 3 6 8)
theorem t199965_ok : checkTreeNode 12 85 14 [3,1,13,7,9,6,5,12,0,8,2] [] [] t199965 = true := by
  decide +kernel
def t199964 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199964_ok : checkTreeNode 12 85 14 [3,1,0,7,9,6,5,12,0,8,2] [13] [] t199964 = true := by
  decide +kernel
def t182939 : CertTree := (.conflictDup 6 8 8 11)
theorem t182939_ok : checkTreeNode 12 85 13 [3,1,0,0,10,6,5,12,8,7,2] [] [] t182939 = true := by
  decide +kernel
def t182938 : CertTree := (.branch false t200003 [(2,t200004),(7,t200005)])
theorem t182938_ok : checkTreeNode 12 85 13 [3,1,0,12,10,6,5,0,8,7,2] [] [] t182938 = true := by
  dsimp only [t182938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200003_ok,t200004_ok,t200005_ok]
  decide +kernel
def t182937 : CertTree := (.conflictDup 0 3 4 6)
theorem t182937_ok : checkTreeNode 12 85 13 [3,1,12,0,10,6,5,0,8,7,2] [] [] t182937 = true := by
  decide +kernel
def t182936 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t182936_ok : checkTreeNode 12 85 13 [3,1,0,0,10,6,5,0,8,7,2] [12] [] t182936 = true := by
  decide +kernel
def t182935 : CertTree := (.conflictDup 6 8 8 11)
theorem t182935_ok : checkTreeNode 12 85 13 [3,1,0,10,0,6,5,12,8,7,2] [] [] t182935 = true := by
  decide +kernel
def t182934 : CertTree := (.branch false t200000 [(2,t200001),(7,t200002)])
theorem t182934_ok : checkTreeNode 12 85 13 [3,1,0,10,12,6,5,0,8,7,2] [] [] t182934 = true := by
  dsimp only [t182934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200000_ok,t200001_ok,t200002_ok]
  decide +kernel
def t182933 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t182933_ok : checkTreeNode 12 85 13 [3,1,12,10,0,6,5,0,8,7,2] [] [] t182933 = true := by
  decide +kernel
def t182932 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182932_ok : checkTreeNode 12 85 13 [3,1,0,10,0,6,5,0,8,7,2] [12] [] t182932 = true := by
  decide +kernel
def t182931 : CertTree := (.conflictDup 4 7 8 11)
theorem t182931_ok : checkTreeNode 12 85 13 [3,1,0,0,10,6,5,8,12,7,2] [] [] t182931 = true := by
  decide +kernel
def t182930 : CertTree := (.advance 6 8 t199999)
theorem t182930_ok : checkTreeNode 12 85 13 [3,1,0,12,10,6,5,8,0,7,2] [] [] t182930 = true := by
  dsimp only [t182930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199999_ok]
  decide +kernel
def t182929 : CertTree := (.conflictDup 1 3 6 8)
theorem t182929_ok : checkTreeNode 12 85 13 [3,1,12,0,10,6,5,8,0,7,2] [] [] t182929 = true := by
  decide +kernel
def t182928 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182928_ok : checkTreeNode 12 85 13 [3,1,0,0,10,6,5,8,0,7,2] [12] [] t182928 = true := by
  decide +kernel
def t182927 : CertTree := (.conflictDup 5 8 8 10)
theorem t182927_ok : checkTreeNode 12 85 13 [3,1,0,10,0,6,5,8,12,7,2] [] [] t182927 = true := by
  decide +kernel
def t182926 : CertTree := (.advance 6 8 t199998)
theorem t182926_ok : checkTreeNode 12 85 13 [3,1,0,10,12,6,5,8,0,7,2] [] [] t182926 = true := by
  dsimp only [t182926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199998_ok]
  decide +kernel
def t182925 : CertTree := (.conflictDup 1 3 6 8)
theorem t182925_ok : checkTreeNode 12 85 13 [3,1,12,10,0,6,5,8,0,7,2] [] [] t182925 = true := by
  decide +kernel
def t182924 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182924_ok : checkTreeNode 12 85 13 [3,1,0,10,0,6,5,8,0,7,2] [12] [] t182924 = true := by
  decide +kernel
def t182923 : CertTree := (.conflictDup 5 8 8 11)
theorem t182923_ok : checkTreeNode 12 85 13 [3,1,0,0,8,6,5,10,12,7,2] [] [] t182923 = true := by
  decide +kernel
def t182922 : CertTree := (.branch false t199995 [(2,t199996),(8,t199997)])
theorem t182922_ok : checkTreeNode 12 85 13 [3,1,0,12,8,6,5,10,0,7,2] [] [] t182922 = true := by
  dsimp only [t182922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199995_ok,t199996_ok,t199997_ok]
  decide +kernel
def t182921 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t182921_ok : checkTreeNode 12 85 13 [3,1,12,0,8,6,5,10,0,7,2] [] [] t182921 = true := by
  decide +kernel
def t182920 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182920_ok : checkTreeNode 12 85 13 [3,1,0,0,8,6,5,10,0,7,2] [12] [] t182920 = true := by
  decide +kernel
def t182919 : CertTree := (.conflictDup 4 7 8 10)
theorem t182919_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,5,0,12,7,2] [] [] t182919 = true := by
  decide +kernel
def t182918 : CertTree := (.branch false t199992 [(2,t199993),(8,t199994)])
theorem t182918_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,5,12,0,7,2] [] [] t182918 = true := by
  dsimp only [t182918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199992_ok,t199993_ok,t199994_ok]
  decide +kernel
def t182917 : CertTree := (.dual 10000 [(3333,p 0xba2420e),(3334,p 0x4210)] [])
theorem t182917_ok : checkTreeNode 12 85 13 [3,1,12,10,8,6,5,0,0,7,2] [] [] t182917 = true := by
  decide +kernel
def t182916 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182916_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,5,0,0,7,2] [12] [] t182916 = true := by
  decide +kernel
def t182915 : CertTree := (.conflictDup 6 8 8 10)
theorem t182915_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,5,12,10,7,2] [] [] t182915 = true := by
  decide +kernel
def t182914 : CertTree := (.branch false t199989 [(2,t199990),(7,t199991)])
theorem t182914_ok : checkTreeNode 12 85 13 [3,1,0,8,12,6,5,0,10,7,2] [] [] t182914 = true := by
  dsimp only [t182914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199989_ok,t199990_ok,t199991_ok]
  decide +kernel
def t182913 : CertTree := (.advance 1 3 t199988)
theorem t182913_ok : checkTreeNode 12 85 13 [3,1,12,8,0,6,5,0,10,7,2] [] [] t182913 = true := by
  dsimp only [t182913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199988_ok]
  decide +kernel
def t182912 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182912_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,5,0,10,7,2] [12] [] t182912 = true := by
  decide +kernel
def t182911 : CertTree := (.conflictDup 5 8 8 11)
theorem t182911_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,5,10,12,7,2] [] [] t182911 = true := by
  decide +kernel
def t182910 : CertTree := (.branch false t199985 [(2,t199986),(8,t199987)])
theorem t182910_ok : checkTreeNode 12 85 13 [3,1,0,8,12,6,5,10,0,7,2] [] [] t182910 = true := by
  dsimp only [t182910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199985_ok,t199986_ok,t199987_ok]
  decide +kernel
def t182909 : CertTree := (.conflictDup 1 4 5 8)
theorem t182909_ok : checkTreeNode 12 85 13 [3,1,12,8,0,6,5,10,0,7,2] [] [] t182909 = true := by
  decide +kernel
def t182908 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182908_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,5,10,0,7,2] [12] [] t182908 = true := by
  decide +kernel
def t182907 : CertTree := (.conflictDup 4 7 8 11)
theorem t182907_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,5,0,12,7,2] [] [] t182907 = true := by
  decide +kernel
def t182906 : CertTree := (.branch false t199982 [(2,t199983),(8,t199984)])
theorem t182906_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,5,12,0,7,2] [] [] t182906 = true := by
  dsimp only [t182906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199982_ok,t199983_ok,t199984_ok]
  decide +kernel
def t182905 : CertTree := (.conflictDup 1 4 4 7)
theorem t182905_ok : checkTreeNode 12 85 13 [3,1,12,8,10,6,5,0,0,7,2] [] [] t182905 = true := by
  decide +kernel
def t182904 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182904_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,5,0,0,7,2] [12] [] t182904 = true := by
  decide +kernel
def t182903 : CertTree := (.conflictDup 6 8 8 11)
theorem t182903_ok : checkTreeNode 12 85 13 [3,1,0,9,0,6,5,12,7,8,2] [] [] t182903 = true := by
  decide +kernel
def t182902 : CertTree := (.branch false t199979 [(2,t199980),(7,t199981)])
theorem t182902_ok : checkTreeNode 12 85 13 [3,1,0,9,12,6,5,0,7,8,2] [] [] t182902 = true := by
  dsimp only [t182902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199979_ok,t199980_ok,t199981_ok]
  decide +kernel
def t182901 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t182901_ok : checkTreeNode 12 85 13 [3,1,12,9,0,6,5,0,7,8,2] [] [] t182901 = true := by
  decide +kernel
def t182900 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182900_ok : checkTreeNode 12 85 13 [3,1,0,9,0,6,5,0,7,8,2] [12] [] t182900 = true := by
  decide +kernel
def t182899 : CertTree := (.branch false t199975 [(2,t199976),(3,t199977),(8,t199978)])
theorem t182899_ok : checkTreeNode 12 85 13 [3,1,0,0,9,6,5,7,0,8,2] [] [] t182899 = true := by
  dsimp only [t182899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199975_ok,t199976_ok,t199977_ok,t199978_ok]
  decide +kernel
def t182898 : CertTree := (.branch false t199971 [(2,t199972),(4,t199973),(8,t199974)])
theorem t182898_ok : checkTreeNode 12 85 13 [3,1,0,9,0,6,5,7,0,8,2] [] [] t182898 = true := by
  dsimp only [t182898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199971_ok,t199972_ok,t199973_ok,t199974_ok]
  decide +kernel
def t182897 : CertTree := (.conflictDup 6 8 8 10)
theorem t182897_ok : checkTreeNode 12 85 13 [3,1,0,0,7,6,5,12,9,8,2] [] [] t182897 = true := by
  decide +kernel
def t182896 : CertTree := (.conflictDup 3 5 8 11)
theorem t182896_ok : checkTreeNode 12 85 13 [3,1,0,12,7,6,5,0,9,8,2] [] [] t182896 = true := by
  decide +kernel
def t182895 : CertTree := (.conflictDup 1 3 4 6)
theorem t182895_ok : checkTreeNode 12 85 13 [3,1,12,0,7,6,5,0,9,8,2] [] [] t182895 = true := by
  decide +kernel
def t182894 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t182894_ok : checkTreeNode 12 85 13 [3,1,0,0,7,6,5,0,9,8,2] [12] [] t182894 = true := by
  decide +kernel
def t182893 : CertTree := (.conflictDup 5 8 8 10)
theorem t182893_ok : checkTreeNode 12 85 13 [3,1,0,0,7,6,5,9,12,8,2] [] [] t182893 = true := by
  decide +kernel
def t182892 : CertTree := (.dual 10000 [(3333,p 0x4a521c318818c2),(6667,p 0x4a52)] [])
theorem t182892_ok : checkTreeNode 12 85 13 [3,1,0,12,7,6,5,9,0,8,2] [] [] t182892 = true := by
  decide +kernel
def t182891 : CertTree := (.conflictDup 1 3 4 6)
theorem t182891_ok : checkTreeNode 12 85 13 [3,1,12,0,7,6,5,9,0,8,2] [] [] t182891 = true := by
  decide +kernel
def t182890 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182890_ok : checkTreeNode 12 85 13 [3,1,0,0,7,6,5,9,0,8,2] [12] [] t182890 = true := by
  decide +kernel
def t182889 : CertTree := (.conflictDup 3 6 8 11)
theorem t182889_ok : checkTreeNode 12 85 13 [3,1,0,9,7,6,5,0,12,8,2] [] [] t182889 = true := by
  decide +kernel
def t182888 : CertTree := (.advance 4 6 t199970)
theorem t182888_ok : checkTreeNode 12 85 13 [3,1,0,9,7,6,5,12,0,8,2] [] [] t182888 = true := by
  dsimp only [t182888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199970_ok]
  decide +kernel
def t182887 : CertTree := (.conflictDup 1 3 4 6)
theorem t182887_ok : checkTreeNode 12 85 13 [3,1,12,9,7,6,5,0,0,8,2] [] [] t182887 = true := by
  decide +kernel
def t182886 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182886_ok : checkTreeNode 12 85 13 [3,1,0,9,7,6,5,0,0,8,2] [12] [] t182886 = true := by
  decide +kernel
def t182885 : CertTree := (.conflictDup 6 8 8 10)
theorem t182885_ok : checkTreeNode 12 85 13 [3,1,0,7,0,6,5,12,9,8,2] [] [] t182885 = true := by
  decide +kernel
def t182884 : CertTree := (.conflictDup 3 5 8 11)
theorem t182884_ok : checkTreeNode 12 85 13 [3,1,0,7,12,6,5,0,9,8,2] [] [] t182884 = true := by
  decide +kernel
def t182883 : CertTree := (.conflictDup 2 4 8 11)
theorem t182883_ok : checkTreeNode 12 85 13 [3,1,12,7,0,6,5,0,9,8,2] [] [] t182883 = true := by
  decide +kernel
def t182882 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t182882_ok : checkTreeNode 12 85 13 [3,1,0,7,0,6,5,0,9,8,2] [12] [] t182882 = true := by
  decide +kernel
def t182881 : CertTree := (.conflictDup 5 8 8 10)
theorem t182881_ok : checkTreeNode 12 85 13 [3,1,0,7,0,6,5,9,12,8,2] [] [] t182881 = true := by
  decide +kernel
def t182880 : CertTree := (.branch false t199967 [(2,t199968),(8,t199969)])
theorem t182880_ok : checkTreeNode 12 85 13 [3,1,0,7,12,6,5,9,0,8,2] [] [] t182880 = true := by
  dsimp only [t182880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199967_ok,t199968_ok,t199969_ok]
  decide +kernel
def t182879 : CertTree := (.conflictDup 1 4 5 8)
theorem t182879_ok : checkTreeNode 12 85 13 [3,1,12,7,0,6,5,9,0,8,2] [] [] t182879 = true := by
  decide +kernel
def t182878 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t182878_ok : checkTreeNode 12 85 13 [3,1,0,7,0,6,5,9,0,8,2] [12] [] t182878 = true := by
  decide +kernel
def t182877 : CertTree := (.conflictDup 3 6 8 11)
theorem t182877_ok : checkTreeNode 12 85 13 [3,1,0,7,9,6,5,0,12,8,2] [] [] t182877 = true := by
  decide +kernel
def t182876 : CertTree := (.branch false t199964 [(2,t199965),(8,t199966)])
theorem t182876_ok : checkTreeNode 12 85 13 [3,1,0,7,9,6,5,12,0,8,2] [] [] t182876 = true := by
  dsimp only [t182876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199964_ok,t199965_ok,t199966_ok]
  decide +kernel
def t182875 : CertTree := (.conflictDup 1 4 4 7)
theorem t182875_ok : checkTreeNode 12 85 13 [3,1,12,7,9,6,5,0,0,8,2] [] [] t182875 = true := by
  decide +kernel
def t182874 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182874_ok : checkTreeNode 12 85 13 [3,1,0,7,9,6,5,0,0,8,2] [12] [] t182874 = true := by
  decide +kernel
def t152791 : CertTree := (.branch false t182936 [(2,t182937),(3,t182938),(7,t182939)])
theorem t152791_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,5,0,8,7,2] [] [] t152791 = true := by
  dsimp only [t152791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182936_ok,t182937_ok,t182938_ok,t182939_ok]
  decide +kernel
def t152790 : CertTree := (.branch false t182932 [(2,t182933),(4,t182934),(7,t182935)])
theorem t152790_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,5,0,8,7,2] [] [] t152790 = true := by
  dsimp only [t152790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182932_ok,t182933_ok,t182934_ok,t182935_ok]
  decide +kernel
def t152789 : CertTree := (.branch false t182928 [(2,t182929),(3,t182930),(8,t182931)])
theorem t152789_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,5,8,0,7,2] [] [] t152789 = true := by
  dsimp only [t152789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182928_ok,t182929_ok,t182930_ok,t182931_ok]
  decide +kernel
def t152788 : CertTree := (.branch false t182924 [(2,t182925),(4,t182926),(8,t182927)])
theorem t152788_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,5,8,0,7,2] [] [] t152788 = true := by
  dsimp only [t152788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182924_ok,t182925_ok,t182926_ok,t182927_ok]
  decide +kernel
def t152787 : CertTree := (.branch false t182920 [(2,t182921),(3,t182922),(8,t182923)])
theorem t152787_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,5,10,0,7,2] [] [] t152787 = true := by
  dsimp only [t152787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182920_ok,t182921_ok,t182922_ok,t182923_ok]
  decide +kernel
def t152786 : CertTree := (.branch false t182916 [(2,t182917),(7,t182918),(8,t182919)])
theorem t152786_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,5,0,0,7,2] [] [] t152786 = true := by
  dsimp only [t152786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182916_ok,t182917_ok,t182918_ok,t182919_ok]
  decide +kernel
def t152785 : CertTree := (.branch false t182912 [(2,t182913),(4,t182914),(7,t182915)])
theorem t152785_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,5,0,10,7,2] [] [] t152785 = true := by
  dsimp only [t152785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182912_ok,t182913_ok,t182914_ok,t182915_ok]
  decide +kernel
def t152784 : CertTree := (.branch false t182908 [(2,t182909),(4,t182910),(8,t182911)])
theorem t152784_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,5,10,0,7,2] [] [] t152784 = true := by
  dsimp only [t152784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182908_ok,t182909_ok,t182910_ok,t182911_ok]
  decide +kernel
def t152783 : CertTree := (.branch false t182904 [(2,t182905),(7,t182906),(8,t182907)])
theorem t152783_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,5,0,0,7,2] [] [] t152783 = true := by
  dsimp only [t152783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182904_ok,t182905_ok,t182906_ok,t182907_ok]
  decide +kernel
def t152782 : CertTree := (.branch false t182900 [(2,t182901),(4,t182902),(7,t182903)])
theorem t152782_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,5,0,7,8,2] [] [] t152782 = true := by
  dsimp only [t152782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182900_ok,t182901_ok,t182902_ok,t182903_ok]
  decide +kernel
def t152781 : CertTree := (.advance 6 8 t182899)
theorem t152781_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,5,7,0,8,2] [] [] t152781 = true := by
  dsimp only [t152781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182899_ok]
  decide +kernel
def t152780 : CertTree := (.advance 6 8 t182898)
theorem t152780_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,5,7,0,8,2] [] [] t152780 = true := by
  dsimp only [t152780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182898_ok]
  decide +kernel
def t152779 : CertTree := (.branch false t182894 [(2,t182895),(3,t182896),(7,t182897)])
theorem t152779_ok : checkTreeNode 12 85 12 [3,1,0,0,7,6,5,0,9,8,2] [] [] t152779 = true := by
  dsimp only [t152779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182894_ok,t182895_ok,t182896_ok,t182897_ok]
  decide +kernel
def t152778 : CertTree := (.branch false t182890 [(2,t182891),(3,t182892),(8,t182893)])
theorem t152778_ok : checkTreeNode 12 85 12 [3,1,0,0,7,6,5,9,0,8,2] [] [] t152778 = true := by
  dsimp only [t152778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182890_ok,t182891_ok,t182892_ok,t182893_ok]
  decide +kernel
def t152777 : CertTree := (.branch false t182886 [(2,t182887),(7,t182888),(8,t182889)])
theorem t152777_ok : checkTreeNode 12 85 12 [3,1,0,9,7,6,5,0,0,8,2] [] [] t152777 = true := by
  dsimp only [t152777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182886_ok,t182887_ok,t182888_ok,t182889_ok]
  decide +kernel
def t152776 : CertTree := (.branch false t182882 [(2,t182883),(4,t182884),(7,t182885)])
theorem t152776_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,5,0,9,8,2] [] [] t152776 = true := by
  dsimp only [t152776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182882_ok,t182883_ok,t182884_ok,t182885_ok]
  decide +kernel
def t152775 : CertTree := (.branch false t182878 [(2,t182879),(4,t182880),(8,t182881)])
theorem t152775_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,5,9,0,8,2] [] [] t152775 = true := by
  dsimp only [t152775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182878_ok,t182879_ok,t182880_ok,t182881_ok]
  decide +kernel
def t152774 : CertTree := (.branch false t182874 [(2,t182875),(7,t182876),(8,t182877)])
theorem t152774_ok : checkTreeNode 12 85 12 [3,1,0,7,9,6,5,0,0,8,2] [] [] t152774 = true := by
  dsimp only [t152774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182874_ok,t182875_ok,t182876_ok,t182877_ok]
  decide +kernel
def t113138 : CertTree := (.conflictDup 6 8 8 10)
theorem t113138_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,5,10,8,7,2] [] [] t113138 = true := by
  decide +kernel
def t113137 : CertTree := (.advance 5 7 t152791)
theorem t113137_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,5,0,8,7,2] [] [] t113137 = true := by
  dsimp only [t113137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152791_ok]
  decide +kernel
def t113136 : CertTree := (.advance 5 7 t152790)
theorem t113136_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,5,0,8,7,2] [] [] t113136 = true := by
  dsimp only [t113136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152790_ok]
  decide +kernel
def t113135 : CertTree := (.conflictDup 1 3 5 7)
theorem t113135_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,5,0,8,7,2] [] [] t113135 = true := by
  decide +kernel
def t113134 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t113134_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,5,0,8,7,2] [10] [] t113134 = true := by
  decide +kernel
def t113133 : CertTree := (.conflictDup 5 8 8 11)
theorem t113133_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,5,8,10,7,2] [] [] t113133 = true := by
  decide +kernel
def t113132 : CertTree := (.advance 5 7 t152789)
theorem t113132_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,5,8,0,7,2] [] [] t113132 = true := by
  dsimp only [t113132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152789_ok]
  decide +kernel
def t113131 : CertTree := (.advance 5 7 t152788)
theorem t113131_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,5,8,0,7,2] [] [] t113131 = true := by
  dsimp only [t113131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152788_ok]
  decide +kernel
def t113130 : CertTree := (.conflictDup 1 3 5 7)
theorem t113130_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,5,8,0,7,2] [] [] t113130 = true := by
  decide +kernel
def t113129 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113129_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,5,8,0,7,2] [10] [] t113129 = true := by
  decide +kernel
def t113128 : CertTree := (.conflictDup 4 7 8 11)
theorem t113128_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,5,0,10,7,2] [] [] t113128 = true := by
  decide +kernel
def t113127 : CertTree := (.advance 5 7 t152787)
theorem t113127_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,5,10,0,7,2] [] [] t113127 = true := by
  dsimp only [t113127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152787_ok]
  decide +kernel
def t113126 : CertTree := (.advance 5 7 t152786)
theorem t113126_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,5,0,0,7,2] [] [] t113126 = true := by
  dsimp only [t113126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152786_ok]
  decide +kernel
def t113125 : CertTree := (.conflictDup 1 3 5 7)
theorem t113125_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,5,0,0,7,2] [] [] t113125 = true := by
  decide +kernel
def t113124 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113124_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,5,0,0,7,2] [10] [] t113124 = true := by
  decide +kernel
def t113123 : CertTree := (.advance 5 7 t152785)
theorem t113123_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,5,0,10,7,2] [] [] t113123 = true := by
  dsimp only [t113123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152785_ok]
  decide +kernel
def t113122 : CertTree := (.advance 5 7 t152784)
theorem t113122_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,5,10,0,7,2] [] [] t113122 = true := by
  dsimp only [t113122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152784_ok]
  decide +kernel
def t113121 : CertTree := (.advance 5 7 t152783)
theorem t113121_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,5,0,0,7,2] [] [] t113121 = true := by
  dsimp only [t113121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152783_ok]
  decide +kernel
def t113120 : CertTree := (.conflictDup 1 3 5 7)
theorem t113120_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,5,0,0,7,2] [] [] t113120 = true := by
  decide +kernel
def t113119 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113119_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,5,0,0,7,2] [10] [] t113119 = true := by
  decide +kernel
def t113118 : CertTree := (.advance 5 7 t152782)
theorem t113118_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,5,0,7,8,2] [] [] t113118 = true := by
  dsimp only [t113118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152782_ok]
  decide +kernel
def t113117 : CertTree := (.conflictDup 4 7 8 11)
theorem t113117_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,5,0,7,10,2] [] [] t113117 = true := by
  decide +kernel
def t113116 : CertTree := (.conflictDup 3 5 7 9)
theorem t113116_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,5,10,7,0,2] [] [] t113116 = true := by
  decide +kernel
def t113115 : CertTree := (.conflictDup 1 3 5 7)
theorem t113115_ok : checkTreeNode 12 85 11 [3,1,10,9,8,6,5,0,7,0,2] [] [] t113115 = true := by
  decide +kernel
def t113114 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113114_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,5,0,7,0,2] [10] [] t113114 = true := by
  decide +kernel
def t113113 : CertTree := (.conflictDup 3 5 8 10)
theorem t113113_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,5,0,7,10,2] [] [] t113113 = true := by
  decide +kernel
def t113112 : CertTree := (.conflictDup 3 5 7 9)
theorem t113112_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,5,10,7,0,2] [] [] t113112 = true := by
  decide +kernel
def t113111 : CertTree := (.conflictDup 1 3 5 7)
theorem t113111_ok : checkTreeNode 12 85 11 [3,1,10,8,9,6,5,0,7,0,2] [] [] t113111 = true := by
  decide +kernel
def t113110 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113110_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,5,0,7,0,2] [10] [] t113110 = true := by
  decide +kernel
def t113109 : CertTree := (.advance 5 7 t152781)
theorem t113109_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,5,7,0,8,2] [] [] t113109 = true := by
  dsimp only [t113109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152781_ok]
  decide +kernel
def t113108 : CertTree := (.advance 5 7 t152780)
theorem t113108_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,5,7,0,8,2] [] [] t113108 = true := by
  dsimp only [t113108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152780_ok]
  decide +kernel
def t113107 : CertTree := (.advance 5 7 t152779)
theorem t113107_ok : checkTreeNode 12 85 11 [3,1,0,0,7,6,5,0,9,8,2] [] [] t113107 = true := by
  dsimp only [t113107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152779_ok]
  decide +kernel
def t113106 : CertTree := (.advance 5 7 t152778)
theorem t113106_ok : checkTreeNode 12 85 11 [3,1,0,0,7,6,5,9,0,8,2] [] [] t113106 = true := by
  dsimp only [t113106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152778_ok]
  decide +kernel
def t113105 : CertTree := (.advance 5 7 t152777)
theorem t113105_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,5,0,0,8,2] [] [] t113105 = true := by
  dsimp only [t113105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152777_ok]
  decide +kernel
def t113104 : CertTree := (.conflictDup 4 7 8 10)
theorem t113104_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,5,0,8,10,2] [] [] t113104 = true := by
  decide +kernel
def t113103 : CertTree := (.conflictDup 4 7 7 9)
theorem t113103_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,5,10,8,0,2] [] [] t113103 = true := by
  decide +kernel
def t113102 : CertTree := (.conflictDup 1 3 5 7)
theorem t113102_ok : checkTreeNode 12 85 11 [3,1,10,9,7,6,5,0,8,0,2] [] [] t113102 = true := by
  decide +kernel
def t113101 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113101_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,5,0,8,0,2] [10] [] t113101 = true := by
  decide +kernel
def t113100 : CertTree := (.advance 5 7 t152776)
theorem t113100_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,5,0,9,8,2] [] [] t113100 = true := by
  dsimp only [t113100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152776_ok]
  decide +kernel
def t113099 : CertTree := (.advance 5 7 t152775)
theorem t113099_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,5,9,0,8,2] [] [] t113099 = true := by
  dsimp only [t113099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152775_ok]
  decide +kernel
def t113098 : CertTree := (.advance 5 7 t152774)
theorem t113098_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,5,0,0,8,2] [] [] t113098 = true := by
  dsimp only [t113098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152774_ok]
  decide +kernel
def t113097 : CertTree := (.conflictDup 4 7 8 11)
theorem t113097_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,5,0,8,10,2] [] [] t113097 = true := by
  decide +kernel
def t113096 : CertTree := (.conflictDup 4 6 6 8)
theorem t113096_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,5,10,8,0,2] [] [] t113096 = true := by
  decide +kernel
def t113095 : CertTree := (.conflictDup 1 3 5 7)
theorem t113095_ok : checkTreeNode 12 85 11 [3,1,10,7,9,6,5,0,8,0,2] [] [] t113095 = true := by
  decide +kernel
def t113094 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113094_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,5,0,8,0,2] [10] [] t113094 = true := by
  decide +kernel
def t74402 : CertTree := (.branch false t113134 [(2,t113135),(3,t113136),(4,t113137),(7,t113138)])
theorem t74402_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,5,0,8,7,2] [] [] t74402 = true := by
  dsimp only [t74402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113134_ok,t113135_ok,t113136_ok,t113137_ok,t113138_ok]
  decide +kernel
def t74401 : CertTree := (.branch false t113129 [(2,t113130),(3,t113131),(4,t113132),(8,t113133)])
theorem t74401_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,5,8,0,7,2] [] [] t74401 = true := by
  dsimp only [t74401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113129_ok,t113130_ok,t113131_ok,t113132_ok,t113133_ok]
  decide +kernel
def t74400 : CertTree := (.branch false t113124 [(2,t113125),(3,t113126),(7,t113127),(8,t113128)])
theorem t74400_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,5,0,0,7,2] [] [] t74400 = true := by
  dsimp only [t74400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113124_ok,t113125_ok,t113126_ok,t113127_ok,t113128_ok]
  decide +kernel
def t74399 : CertTree := (.branch false t113119 [(2,t113120),(4,t113121),(7,t113122),(8,t113123)])
theorem t74399_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,0,0,7,2] [] [] t74399 = true := by
  dsimp only [t74399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113119_ok,t113120_ok,t113121_ok,t113122_ok,t113123_ok]
  decide +kernel
def t74398 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74398_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,5,9,7,8,2] [] [] t74398 = true := by
  decide +kernel
def t74397 : CertTree := (.conflictDup 4 6 8 10)
theorem t74397_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,5,0,7,8,2] [] [] t74397 = true := by
  decide +kernel
def t74396 : CertTree := (.advance 9 11 t113118)
theorem t74396_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,5,0,7,8,2] [] [] t74396 = true := by
  dsimp only [t74396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113118_ok]
  decide +kernel
def t74395 : CertTree := (.conflictDup 1 3 9 11)
theorem t74395_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,5,0,7,8,2] [] [] t74395 = true := by
  decide +kernel
def t74394 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t74394_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,5,0,7,8,2] [9] [] t74394 = true := by
  decide +kernel
def t74393 : CertTree := (.conflictDup 5 7 9 11)
theorem t74393_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,5,0,7,9,2] [] [] t74393 = true := by
  decide +kernel
def t74392 : CertTree := (.conflictDup 4 6 6 8)
theorem t74392_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,5,9,7,0,2] [] [] t74392 = true := by
  decide +kernel
def t74391 : CertTree := (.branch false t113114 [(2,t113115),(7,t113116),(9,t113117)])
theorem t74391_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,5,0,7,0,2] [] [] t74391 = true := by
  dsimp only [t74391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113114_ok,t113115_ok,t113116_ok,t113117_ok]
  decide +kernel
def t74390 : CertTree := (.dual 10007 [(455,p 0xb96a4972d0716830941488e41872083102),(227,p 0x5a944c841c2108),(2500,p 0x16a5084202108)] [])
theorem t74390_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,5,0,7,0,2] [] [] t74390 = true := by
  decide +kernel
def t74389 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74389_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,5,0,7,0,2] [9] [] t74389 = true := by
  decide +kernel
def t74388 : CertTree := (.conflictDup 5 7 9 11)
theorem t74388_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,0,7,9,2] [] [] t74388 = true := by
  decide +kernel
def t74387 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74387_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,9,7,0,2] [] [] t74387 = true := by
  decide +kernel
def t74386 : CertTree := (.branch false t113110 [(2,t113111),(7,t113112),(9,t113113)])
theorem t74386_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,5,0,7,0,2] [] [] t74386 = true := by
  dsimp only [t74386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113110_ok,t113111_ok,t113112_ok,t113113_ok]
  decide +kernel
def t74385 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74385_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,5,0,7,0,2] [] [] t74385 = true := by
  decide +kernel
def t74384 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74384_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,0,7,0,2] [9] [] t74384 = true := by
  decide +kernel
def t74383 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74383_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,5,7,9,8,2] [] [] t74383 = true := by
  decide +kernel
def t74382 : CertTree := (.advance 9 11 t113109)
theorem t74382_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,5,7,0,8,2] [] [] t74382 = true := by
  dsimp only [t74382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113109_ok]
  decide +kernel
def t74381 : CertTree := (.advance 9 11 t113108)
theorem t74381_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,5,7,0,8,2] [] [] t74381 = true := by
  dsimp only [t74381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113108_ok]
  decide +kernel
def t74380 : CertTree := (.conflictDup 1 3 9 11)
theorem t74380_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,5,7,0,8,2] [] [] t74380 = true := by
  decide +kernel
def t74379 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t74379_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,5,7,0,8,2] [9] [] t74379 = true := by
  decide +kernel
def t74378 : CertTree := (.conflictDup 5 7 9 11)
theorem t74378_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,7,0,9,2] [] [] t74378 = true := by
  decide +kernel
def t74377 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74377_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,7,9,0,2] [] [] t74377 = true := by
  decide +kernel
def t74376 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74376_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,5,7,0,0,2] [] [] t74376 = true := by
  decide +kernel
def t74375 : CertTree := (.conflictDup 1 4 5 8)
theorem t74375_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,5,7,0,0,2] [] [] t74375 = true := by
  decide +kernel
def t74374 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74374_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,5,7,0,0,2] [9] [] t74374 = true := by
  decide +kernel
def t74373 : CertTree := (.advance 9 11 t113107)
theorem t74373_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,5,0,9,8,2] [] [] t74373 = true := by
  dsimp only [t74373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113107_ok]
  decide +kernel
def t74372 : CertTree := (.advance 9 11 t113106)
theorem t74372_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,5,9,0,8,2] [] [] t74372 = true := by
  dsimp only [t74372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113106_ok]
  decide +kernel
def t74371 : CertTree := (.advance 9 11 t113105)
theorem t74371_ok : checkTreeNode 12 85 10 [3,1,0,9,7,6,5,0,0,8,2] [] [] t74371 = true := by
  dsimp only [t74371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113105_ok]
  decide +kernel
def t74370 : CertTree := (.conflictDup 1 3 9 11)
theorem t74370_ok : checkTreeNode 12 85 10 [3,1,9,0,7,6,5,0,0,8,2] [] [] t74370 = true := by
  decide +kernel
def t74369 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t74369_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,5,0,0,8,2] [9] [] t74369 = true := by
  decide +kernel
def t74368 : CertTree := (.conflictDup 5 7 9 11)
theorem t74368_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,5,0,8,9,2] [] [] t74368 = true := by
  decide +kernel
def t74367 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74367_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,5,9,8,0,2] [] [] t74367 = true := by
  decide +kernel
def t74366 : CertTree := (.branch false t113101 [(2,t113102),(7,t113103),(9,t113104)])
theorem t74366_ok : checkTreeNode 12 85 10 [3,1,0,9,7,6,5,0,8,0,2] [] [] t74366 = true := by
  dsimp only [t74366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113101_ok,t113102_ok,t113103_ok,t113104_ok]
  decide +kernel
def t74365 : CertTree := (.conflictDup 0 3 4 6)
theorem t74365_ok : checkTreeNode 12 85 10 [3,1,9,0,7,6,5,0,8,0,2] [] [] t74365 = true := by
  decide +kernel
def t74364 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74364_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,5,0,8,0,2] [9] [] t74364 = true := by
  decide +kernel
def t74363 : CertTree := (.advance 9 11 t113100)
theorem t74363_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,0,9,8,2] [] [] t74363 = true := by
  dsimp only [t74363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113100_ok]
  decide +kernel
def t74362 : CertTree := (.advance 9 11 t113099)
theorem t74362_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,9,0,8,2] [] [] t74362 = true := by
  dsimp only [t74362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113099_ok]
  decide +kernel
def t74361 : CertTree := (.advance 9 11 t113098)
theorem t74361_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,5,0,0,8,2] [] [] t74361 = true := by
  dsimp only [t74361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113098_ok]
  decide +kernel
def t74360 : CertTree := (.conflictDup 1 3 9 11)
theorem t74360_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,5,0,0,8,2] [] [] t74360 = true := by
  decide +kernel
def t74359 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t74359_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,0,0,8,2] [9] [] t74359 = true := by
  decide +kernel
def t74358 : CertTree := (.conflictDup 5 7 9 11)
theorem t74358_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,0,8,9,2] [] [] t74358 = true := by
  decide +kernel
def t74357 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74357_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,9,8,0,2] [] [] t74357 = true := by
  decide +kernel
def t74356 : CertTree := (.branch false t113094 [(2,t113095),(7,t113096),(9,t113097)])
theorem t74356_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,5,0,8,0,2] [] [] t74356 = true := by
  dsimp only [t74356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113094_ok,t113095_ok,t113096_ok,t113097_ok]
  decide +kernel
def t74355 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74355_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,5,0,8,0,2] [] [] t74355 = true := by
  decide +kernel
def t74354 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74354_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,0,8,0,2] [9] [] t74354 = true := by
  decide +kernel
def t74353 : CertTree := (.conflictDup 5 7 9 11)
theorem t74353_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,8,0,9,2] [] [] t74353 = true := by
  decide +kernel
def t74352 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74352_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,8,9,0,2] [] [] t74352 = true := by
  decide +kernel
def t74351 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74351_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,5,8,0,0,2] [] [] t74351 = true := by
  decide +kernel
def t74350 : CertTree := (.conflictDup 0 3 6 8)
theorem t74350_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,5,8,0,0,2] [] [] t74350 = true := by
  decide +kernel
def t74349 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74349_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,5,8,0,0,2] [9] [] t74349 = true := by
  decide +kernel
def t74348 : CertTree := (.conflictDup 5 7 9 11)
theorem t74348_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,5,0,0,9,2] [] [] t74348 = true := by
  decide +kernel
def t74347 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t74347_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,5,0,9,0,2] [] [] t74347 = true := by
  decide +kernel
def t74346 : CertTree := (.conflictDup 4 6 6 8)
theorem t74346_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,5,9,0,0,2] [] [] t74346 = true := by
  decide +kernel
def t74345 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a),(1,p 0x5d75c941c420c),(2,p 0x5d75c841c420c),(3,p 0x2eba2420e),(1,p 0xb5284210)] [])
theorem t74345_ok : checkTreeNode 12 85 10 [3,1,9,7,8,6,5,0,0,0,2] [] [] t74345 = true := by
  decide +kernel
def t74344 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t74344_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,5,0,0,0,2] [9] [] t74344 = true := by
  decide +kernel
def t40048 : CertTree := (.advance 9 11 t74402)
theorem t40048_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,0,8,7,2] [] [] t40048 = true := by
  dsimp only [t40048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74402_ok]
  decide +kernel
def t40047 : CertTree := (.advance 9 11 t74401)
theorem t40047_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,8,0,7,2] [] [] t40047 = true := by
  dsimp only [t40047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74401_ok]
  decide +kernel
def t40046 : CertTree := (.advance 9 11 t74400)
theorem t40046_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,5,0,0,7,2] [] [] t40046 = true := by
  dsimp only [t40046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74400_ok]
  decide +kernel
def t40045 : CertTree := (.advance 9 11 t74399)
theorem t40045_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,5,0,0,7,2] [] [] t40045 = true := by
  dsimp only [t40045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74399_ok]
  decide +kernel
def t40044 : CertTree := (.conflictDup 1 3 9 11)
theorem t40044_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,5,0,0,7,2] [] [] t40044 = true := by
  decide +kernel
def t40043 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t40043_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,0,0,7,2] [8] [] t40043 = true := by
  decide +kernel
def t40042 : CertTree := (.branch false t74394 [(2,t74395),(3,t74396),(4,t74397),(7,t74398)])
theorem t40042_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,0,7,8,2] [] [] t40042 = true := by
  dsimp only [t40042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74394_ok,t74395_ok,t74396_ok,t74397_ok,t74398_ok]
  decide +kernel
def t40041 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t40041_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,8,7,0,2] [] [] t40041 = true := by
  decide +kernel
def t40040 : CertTree := (.branch false t74389 [(2,t74390),(3,t74391),(7,t74392),(9,t74393)])
theorem t40040_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,5,0,7,0,2] [] [] t40040 = true := by
  dsimp only [t40040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74389_ok,t74390_ok,t74391_ok,t74392_ok,t74393_ok]
  decide +kernel
def t40039 : CertTree := (.branch false t74384 [(2,t74385),(4,t74386),(7,t74387),(9,t74388)])
theorem t40039_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,5,0,7,0,2] [] [] t40039 = true := by
  dsimp only [t40039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74384_ok,t74385_ok,t74386_ok,t74387_ok,t74388_ok]
  decide +kernel
def t40038 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(1666,p 0x5a942108162108)] [])
theorem t40038_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,5,0,7,0,2] [] [] t40038 = true := by
  decide +kernel
def t40037 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40037_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,0,7,0,2] [8] [] t40037 = true := by
  decide +kernel
def t40036 : CertTree := (.branch false t74379 [(2,t74380),(3,t74381),(4,t74382),(8,t74383)])
theorem t40036_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,7,0,8,2] [] [] t40036 = true := by
  dsimp only [t40036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74379_ok,t74380_ok,t74381_ok,t74382_ok,t74383_ok]
  decide +kernel
def t40035 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t40035_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,7,8,0,2] [] [] t40035 = true := by
  decide +kernel
def t40034 : CertTree := (.dual 9998 [(476,p 0x175cb4a05a4e2d2612929134618828c2),(794,p 0x2ea92940b1c318818c2),(793,p 0xb92948b1c318818c2),(635,p 0x5c94a42108)] [])
theorem t40034_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,5,7,0,0,2] [] [] t40034 = true := by
  decide +kernel
def t40033 : CertTree := (.branch false t74374 [(2,t74375),(4,t74376),(8,t74377),(9,t74378)])
theorem t40033_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,5,7,0,0,2] [] [] t40033 = true := by
  dsimp only [t40033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74374_ok,t74375_ok,t74376_ok,t74377_ok,t74378_ok]
  decide +kernel
def t40032 : CertTree := (.conflictDup 0 3 6 8)
theorem t40032_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,5,7,0,0,2] [] [] t40032 = true := by
  decide +kernel
def t40031 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40031_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,5,7,0,0,2] [8] [] t40031 = true := by
  decide +kernel
def t40030 : CertTree := (.branch false t74369 [(2,t74370),(3,t74371),(7,t74372),(8,t74373)])
theorem t40030_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,5,0,0,8,2] [] [] t40030 = true := by
  dsimp only [t40030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74369_ok,t74370_ok,t74371_ok,t74372_ok,t74373_ok]
  decide +kernel
def t40029 : CertTree := (.branch false t74364 [(2,t74365),(3,t74366),(7,t74367),(9,t74368)])
theorem t40029_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,5,0,8,0,2] [] [] t40029 = true := by
  dsimp only [t40029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74364_ok,t74365_ok,t74366_ok,t74367_ok,t74368_ok]
  decide +kernel
def t40028 : CertTree := (.conflictDup 4 6 6 8)
theorem t40028_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,5,8,0,0,2] [] [] t40028 = true := by
  decide +kernel
def t40027 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t40027_ok : checkTreeNode 12 85 9 [3,1,0,8,7,6,5,0,0,0,2] [] [] t40027 = true := by
  decide +kernel
def t40026 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(3461,p 0x174c84202108)] [])
theorem t40026_ok : checkTreeNode 12 85 9 [3,1,8,0,7,6,5,0,0,0,2] [] [] t40026 = true := by
  decide +kernel
def t40025 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t40025_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,5,0,0,0,2] [8] [] t40025 = true := by
  decide +kernel
def t40024 : CertTree := (.branch false t74359 [(2,t74360),(4,t74361),(7,t74362),(8,t74363)])
theorem t40024_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,5,0,0,8,2] [] [] t40024 = true := by
  dsimp only [t40024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74359_ok,t74360_ok,t74361_ok,t74362_ok,t74363_ok]
  decide +kernel
def t40023 : CertTree := (.branch false t74354 [(2,t74355),(4,t74356),(7,t74357),(9,t74358)])
theorem t40023_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,5,0,8,0,2] [] [] t40023 = true := by
  dsimp only [t40023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74354_ok,t74355_ok,t74356_ok,t74357_ok,t74358_ok]
  decide +kernel
def t40022 : CertTree := (.branch false t74349 [(2,t74350),(4,t74351),(8,t74352),(9,t74353)])
theorem t40022_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,5,8,0,0,2] [] [] t40022 = true := by
  dsimp only [t40022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74349_ok,t74350_ok,t74351_ok,t74352_ok,t74353_ok]
  decide +kernel
def t40021 : CertTree := (.branch false t74344 [(2,t74345),(7,t74346),(8,t74347),(9,t74348)])
theorem t40021_ok : checkTreeNode 12 85 9 [3,1,0,7,8,6,5,0,0,0,2] [] [] t40021 = true := by
  dsimp only [t40021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74344_ok,t74345_ok,t74346_ok,t74347_ok,t74348_ok]
  decide +kernel
def t40020 : CertTree := (.dual 10000 [(714,p 0x2eba64a0e21061e3148),(715,p 0x2eba6420e21061a2948),(714,p 0x175d121071a2948),(714,p 0x174d121071a2948),(714,p 0x264210)] [])
theorem t40020_ok : checkTreeNode 12 85 9 [3,1,8,7,0,6,5,0,0,0,2] [] [] t40020 = true := by
  decide +kernel
def t40019 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t40019_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,5,0,0,0,2] [8] [] t40019 = true := by
  decide +kernel
def t19755 : CertTree := (.branch false t40043 [(2,t40044),(3,t40045),(4,t40046),(7,t40047),(8,t40048)])
theorem t19755_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,5,0,0,7,2] [] [] t19755 = true := by
  dsimp only [t19755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40043_ok,t40044_ok,t40045_ok,t40046_ok,t40047_ok,t40048_ok]
  decide +kernel
def t19754 : CertTree := (.branch false t40037 [(2,t40038),(3,t40039),(4,t40040),(7,t40041),(9,t40042)])
theorem t19754_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,5,0,7,0,2] [] [] t19754 = true := by
  dsimp only [t19754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40037_ok,t40038_ok,t40039_ok,t40040_ok,t40041_ok,t40042_ok]
  decide +kernel
def t19753 : CertTree := (.branch false t40031 [(2,t40032),(3,t40033),(4,t40034),(8,t40035),(9,t40036)])
theorem t19753_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,5,7,0,0,2] [] [] t19753 = true := by
  dsimp only [t19753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40031_ok,t40032_ok,t40033_ok,t40034_ok,t40035_ok,t40036_ok]
  decide +kernel
def t19752 : CertTree := (.branch false t40025 [(2,t40026),(3,t40027),(7,t40028),(8,t40029),(9,t40030)])
theorem t19752_ok : checkTreeNode 12 85 8 [3,1,0,0,7,6,5,0,0,0,2] [] [] t19752 = true := by
  dsimp only [t19752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40025_ok,t40026_ok,t40027_ok,t40028_ok,t40029_ok,t40030_ok]
  decide +kernel
def t19751 : CertTree := (.branch false t40019 [(2,t40020),(4,t40021),(7,t40022),(8,t40023),(9,t40024)])
theorem t19751_ok : checkTreeNode 12 85 8 [3,1,0,7,0,6,5,0,0,0,2] [] [] t19751 = true := by
  dsimp only [t19751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40019_ok,t40020_ok,t40021_ok,t40022_ok,t40023_ok,t40024_ok]
  decide +kernel
def t19750 : CertTree := (.conflictDup 0 3 5 7)
theorem t19750_ok : checkTreeNode 12 85 8 [3,1,7,0,0,6,5,0,0,0,2] [] [] t19750 = true := by
  decide +kernel
def t19749 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t19749_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,5,0,0,0,2] [7] [] t19749 = true := by
  decide +kernel
def t9077 : CertTree := (.branch false t19749 [(2,t19750),(3,t19751),(4,t19752),(7,t19753),(8,t19754),(9,t19755)])
theorem t9077_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,5,0,0,0,2] [] [] t9077 = true := by
  dsimp only [t9077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19749_ok,t19750_ok,t19751_ok,t19752_ok,t19753_ok,t19754_ok,t19755_ok]
  decide +kernel
end Pure12L85
