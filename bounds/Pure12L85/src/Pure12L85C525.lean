import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189997 : CertTree := (.conflictDup 5 7 9 11)
theorem t189997_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,7,12,2,13,3] [] [] t189997 = true := by
  decide +kernel
def t189996 : CertTree := (.conflictDup 3 5 6 9)
theorem t189996_ok : checkTreeNode 12 85 14 [1,4,6,13,8,9,7,12,2,0,3] [] [] t189996 = true := by
  decide +kernel
def t189995 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t189995_ok : checkTreeNode 12 85 14 [1,4,6,0,8,9,7,12,2,0,3] [13] [] t189995 = true := by
  decide +kernel
def t189994 : CertTree := (.conflictDup 4 6 9 11)
theorem t189994_ok : checkTreeNode 12 85 14 [1,4,6,0,9,7,8,12,2,13,3] [] [] t189994 = true := by
  decide +kernel
def t189993 : CertTree := (.conflictDup 3 5 6 9)
theorem t189993_ok : checkTreeNode 12 85 14 [1,4,6,13,9,7,8,12,2,0,3] [] [] t189993 = true := by
  decide +kernel
def t189992 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t189992_ok : checkTreeNode 12 85 14 [1,4,6,0,9,7,8,12,2,0,3] [13] [] t189992 = true := by
  decide +kernel
def t189991 : CertTree := (.conflictDup 5 7 9 11)
theorem t189991_ok : checkTreeNode 12 85 14 [1,4,6,0,8,7,9,12,2,13,3] [] [] t189991 = true := by
  decide +kernel
def t189990 : CertTree := (.conflictDup 1 4 6 9)
theorem t189990_ok : checkTreeNode 12 85 14 [1,4,6,13,8,7,9,12,2,0,3] [] [] t189990 = true := by
  decide +kernel
def t189989 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t189989_ok : checkTreeNode 12 85 14 [1,4,6,0,8,7,9,12,2,0,3] [13] [] t189989 = true := by
  decide +kernel
def t189988 : CertTree := (.conflictDup 4 6 9 11)
theorem t189988_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,8,12,2,13,3] [] [] t189988 = true := by
  decide +kernel
def t189987 : CertTree := (.conflictDup 3 5 6 8)
theorem t189987_ok : checkTreeNode 12 85 14 [1,4,6,13,7,9,8,12,2,0,3] [] [] t189987 = true := by
  decide +kernel
def t189986 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t189986_ok : checkTreeNode 12 85 14 [1,4,6,0,7,9,8,12,2,0,3] [13] [] t189986 = true := by
  decide +kernel
def t189985 : CertTree := (.conflictDup 4 6 8 10)
theorem t189985_ok : checkTreeNode 12 85 14 [1,4,6,0,7,8,9,12,2,13,3] [] [] t189985 = true := by
  decide +kernel
def t189984 : CertTree := (.conflictDup 1 4 6 9)
theorem t189984_ok : checkTreeNode 12 85 14 [1,4,6,13,7,8,9,12,2,0,3] [] [] t189984 = true := by
  decide +kernel
def t189983 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t189983_ok : checkTreeNode 12 85 14 [1,4,6,0,7,8,9,12,2,0,3] [13] [] t189983 = true := by
  decide +kernel
def t189975 : CertTree := (.conflictDup 3 5 6 8)
theorem t189975_ok : checkTreeNode 12 85 14 [1,3,0,11,8,10,6,13,2,7,5] [] [] t189975 = true := by
  decide +kernel
def t189974 : CertTree := (.conflictDup 1 3 5 7)
theorem t189974_ok : checkTreeNode 12 85 14 [1,3,13,11,8,10,6,0,2,7,5] [] [] t189974 = true := by
  decide +kernel
def t189973 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189973_ok : checkTreeNode 12 85 14 [1,3,0,11,8,10,6,0,2,7,5] [13] [] t189973 = true := by
  decide +kernel
def t189972 : CertTree := (.conflictDup 4 6 6 8)
theorem t189972_ok : checkTreeNode 12 85 14 [1,3,0,10,8,11,6,13,2,7,5] [] [] t189972 = true := by
  decide +kernel
def t189971 : CertTree := (.conflictDup 0 3 5 7)
theorem t189971_ok : checkTreeNode 12 85 14 [1,3,13,10,8,11,6,0,2,7,5] [] [] t189971 = true := by
  decide +kernel
def t189970 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189970_ok : checkTreeNode 12 85 14 [1,3,0,10,8,11,6,0,2,7,5] [13] [] t189970 = true := by
  decide +kernel
def t189969 : CertTree := (.conflictDup 4 7 7 11)
theorem t189969_ok : checkTreeNode 12 85 14 [1,3,0,8,11,10,6,13,2,7,5] [] [] t189969 = true := by
  decide +kernel
def t189968 : CertTree := (.conflictDup 1 3 5 7)
theorem t189968_ok : checkTreeNode 12 85 14 [1,3,13,8,11,10,6,0,2,7,5] [] [] t189968 = true := by
  decide +kernel
def t189967 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189967_ok : checkTreeNode 12 85 14 [1,3,0,8,11,10,6,0,2,7,5] [13] [] t189967 = true := by
  decide +kernel
def t189966 : CertTree := (.conflictDup 4 7 7 11)
theorem t189966_ok : checkTreeNode 12 85 14 [1,3,0,8,10,11,6,13,2,7,5] [] [] t189966 = true := by
  decide +kernel
def t189965 : CertTree := (.conflictDup 0 3 5 7)
theorem t189965_ok : checkTreeNode 12 85 14 [1,3,13,8,10,11,6,0,2,7,5] [] [] t189965 = true := by
  decide +kernel
def t189964 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t189964_ok : checkTreeNode 12 85 14 [1,3,0,8,10,11,6,0,2,7,5] [13] [] t189964 = true := by
  decide +kernel
def t163997 : CertTree := (.conflictDup 5 7 9 11)
theorem t163997_ok : checkTreeNode 12 85 13 [1,4,6,0,9,8,7,0,2,12,3] [] [] t163997 = true := by
  decide +kernel
def t163996 : CertTree := (.dual 5 [(1,p 0xb96a48a52058841842082102)] [])
theorem t163996_ok : checkTreeNode 12 85 13 [1,4,6,0,9,8,7,12,2,0,3] [] [] t163996 = true := by
  decide +kernel
def t163995 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t163995_ok : checkTreeNode 12 85 13 [1,4,6,12,9,8,7,0,2,0,3] [] [] t163995 = true := by
  decide +kernel
def t163994 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t163994_ok : checkTreeNode 12 85 13 [1,4,6,0,9,8,7,0,2,0,3] [12] [] t163994 = true := by
  decide +kernel
def t163993 : CertTree := (.conflictDup 4 6 8 11)
theorem t163993_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,7,0,2,12,3] [] [] t163993 = true := by
  decide +kernel
def t163992 : CertTree := (.branch false t189995 [(3,t189996),(9,t189997)])
theorem t163992_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,7,12,2,0,3] [] [] t163992 = true := by
  dsimp only [t163992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189995_ok,t189996_ok,t189997_ok]
  decide +kernel
def t163991 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t163991_ok : checkTreeNode 12 85 13 [1,4,6,12,8,9,7,0,2,0,3] [] [] t163991 = true := by
  decide +kernel
def t163990 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t163990_ok : checkTreeNode 12 85 13 [1,4,6,0,8,9,7,0,2,0,3] [12] [] t163990 = true := by
  decide +kernel
def t163989 : CertTree := (.conflictDup 5 7 9 11)
theorem t163989_ok : checkTreeNode 12 85 13 [1,4,6,0,9,7,8,0,2,12,3] [] [] t163989 = true := by
  decide +kernel
def t163988 : CertTree := (.branch false t189992 [(3,t189993),(9,t189994)])
theorem t163988_ok : checkTreeNode 12 85 13 [1,4,6,0,9,7,8,12,2,0,3] [] [] t163988 = true := by
  dsimp only [t163988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189992_ok,t189993_ok,t189994_ok]
  decide +kernel
def t163987 : CertTree := (.dual 4 [(1,p 0x172d49264a0e)] [])
theorem t163987_ok : checkTreeNode 12 85 13 [1,4,6,12,9,7,8,0,2,0,3] [] [] t163987 = true := by
  decide +kernel
def t163986 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t163986_ok : checkTreeNode 12 85 13 [1,4,6,0,9,7,8,0,2,0,3] [12] [] t163986 = true := by
  decide +kernel
def t163985 : CertTree := (.conflictDup 4 6 9 11)
theorem t163985_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,9,0,2,12,3] [] [] t163985 = true := by
  decide +kernel
def t163984 : CertTree := (.branch false t189989 [(3,t189990),(9,t189991)])
theorem t163984_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,9,12,2,0,3] [] [] t163984 = true := by
  dsimp only [t163984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189989_ok,t189990_ok,t189991_ok]
  decide +kernel
def t163983 : CertTree := (.dual 10003 [(93,p 0x5cb524b9683894184a0a),(655,p 0x5cb524b968389418420a),(841,p 0x5cb5244a10),(93,p 0x2e5a92),(94,p 0x2e5292)] [])
theorem t163983_ok : checkTreeNode 12 85 13 [1,4,6,12,8,7,9,0,2,0,3] [] [] t163983 = true := by
  decide +kernel
def t163982 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t163982_ok : checkTreeNode 12 85 13 [1,4,6,0,8,7,9,0,2,0,3] [12] [] t163982 = true := by
  decide +kernel
def t163981 : CertTree := (.conflictDup 5 7 8 11)
theorem t163981_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,8,0,2,12,3] [] [] t163981 = true := by
  decide +kernel
def t163980 : CertTree := (.branch false t189986 [(3,t189987),(9,t189988)])
theorem t163980_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,8,12,2,0,3] [] [] t163980 = true := by
  dsimp only [t163980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189986_ok,t189987_ok,t189988_ok]
  decide +kernel
def t163979 : CertTree := (.dual 10001 [(1205,p 0x2e5a925c941c420c),(60,p 0x2e5a9254941c420c),(181,p 0x2e5a924c841c420c),(120,p 0x172d4922420e),(121,p 0x2d4a22420e)] [])
theorem t163979_ok : checkTreeNode 12 85 13 [1,4,6,12,7,9,8,0,2,0,3] [] [] t163979 = true := by
  decide +kernel
def t163978 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t163978_ok : checkTreeNode 12 85 13 [1,4,6,0,7,9,8,0,2,0,3] [12] [] t163978 = true := by
  decide +kernel
def t163977 : CertTree := (.conflictDup 4 6 9 11)
theorem t163977_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,9,0,2,12,3] [] [] t163977 = true := by
  decide +kernel
def t163976 : CertTree := (.branch false t189983 [(3,t189984),(9,t189985)])
theorem t163976_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,9,12,2,0,3] [] [] t163976 = true := by
  dsimp only [t163976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189983_ok,t189984_ok,t189985_ok]
  decide +kernel
def t163975 : CertTree := (.dual 10001 [(1205,p 0x2e5a925c941c420c),(60,p 0x2e5a9254941c420c),(181,p 0x2e5a924c841c420c),(120,p 0x172d4922420e),(121,p 0x2d4a22420e)] [])
theorem t163975_ok : checkTreeNode 12 85 13 [1,4,6,12,7,8,9,0,2,0,3] [] [] t163975 = true := by
  decide +kernel
def t163974 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t163974_ok : checkTreeNode 12 85 13 [1,4,6,0,7,8,9,0,2,0,3] [12] [] t163974 = true := by
  decide +kernel
def t163945 : CertTree := (.branch false t189973 [(2,t189974),(7,t189975)])
theorem t163945_ok : checkTreeNode 12 85 13 [1,3,0,11,8,10,6,0,2,7,5] [] [] t163945 = true := by
  dsimp only [t163945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189973_ok,t189974_ok,t189975_ok]
  decide +kernel
def t163944 : CertTree := (.branch false t189970 [(2,t189971),(7,t189972)])
theorem t163944_ok : checkTreeNode 12 85 13 [1,3,0,10,8,11,6,0,2,7,5] [] [] t163944 = true := by
  dsimp only [t163944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189970_ok,t189971_ok,t189972_ok]
  decide +kernel
def t163943 : CertTree := (.branch false t189967 [(2,t189968),(7,t189969)])
theorem t163943_ok : checkTreeNode 12 85 13 [1,3,0,8,11,10,6,0,2,7,5] [] [] t163943 = true := by
  dsimp only [t163943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189967_ok,t189968_ok,t189969_ok]
  decide +kernel
def t163942 : CertTree := (.branch false t189964 [(2,t189965),(7,t189966)])
theorem t163942_ok : checkTreeNode 12 85 13 [1,3,0,8,10,11,6,0,2,7,5] [] [] t163942 = true := by
  dsimp only [t163942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189964_ok,t189965_ok,t189966_ok]
  decide +kernel
def t163941 : CertTree := (.conflictDup 7 9 9 11)
theorem t163941_ok : checkTreeNode 12 85 13 [1,3,0,10,8,7,6,12,2,9,5] [] [] t163941 = true := by
  decide +kernel
def t163940 : CertTree := (.conflictDup 0 3 8 11)
theorem t163940_ok : checkTreeNode 12 85 13 [1,3,12,10,8,7,6,0,2,9,5] [] [] t163940 = true := by
  decide +kernel
def t163939 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163939_ok : checkTreeNode 12 85 13 [1,3,0,10,8,7,6,0,2,9,5] [12] [] t163939 = true := by
  decide +kernel
def t163938 : CertTree := (.conflictDup 7 9 9 11)
theorem t163938_ok : checkTreeNode 12 85 13 [1,3,0,8,10,7,6,12,2,9,5] [] [] t163938 = true := by
  decide +kernel
def t163937 : CertTree := (.conflictDup 0 3 8 11)
theorem t163937_ok : checkTreeNode 12 85 13 [1,3,12,8,10,7,6,0,2,9,5] [] [] t163937 = true := by
  decide +kernel
def t163936 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163936_ok : checkTreeNode 12 85 13 [1,3,0,8,10,7,6,0,2,9,5] [12] [] t163936 = true := by
  decide +kernel
def t163935 : CertTree := (.conflictDup 3 6 7 11)
theorem t163935_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,6,12,2,8,5] [] [] t163935 = true := by
  decide +kernel
def t163934 : CertTree := (.conflictDup 1 3 8 11)
theorem t163934_ok : checkTreeNode 12 85 13 [1,3,12,9,7,11,6,0,2,8,5] [] [] t163934 = true := by
  decide +kernel
def t163933 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163933_ok : checkTreeNode 12 85 13 [1,3,0,9,7,11,6,0,2,8,5] [12] [] t163933 = true := by
  decide +kernel
def t163932 : CertTree := (.conflictDup 3 6 7 11)
theorem t163932_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,6,12,2,8,5] [] [] t163932 = true := by
  decide +kernel
def t163931 : CertTree := (.conflictDup 1 3 8 11)
theorem t163931_ok : checkTreeNode 12 85 13 [1,3,12,7,9,11,6,0,2,8,5] [] [] t163931 = true := by
  decide +kernel
def t163930 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t163930_ok : checkTreeNode 12 85 13 [1,3,0,7,9,11,6,0,2,8,5] [12] [] t163930 = true := by
  decide +kernel
def t126530 : CertTree := (.branch false t163994 [(3,t163995),(7,t163996),(9,t163997)])
theorem t126530_ok : checkTreeNode 12 85 12 [1,4,6,0,9,8,7,0,2,0,3] [] [] t126530 = true := by
  dsimp only [t126530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163994_ok,t163995_ok,t163996_ok,t163997_ok]
  decide +kernel
def t126529 : CertTree := (.branch false t163990 [(3,t163991),(7,t163992),(9,t163993)])
theorem t126529_ok : checkTreeNode 12 85 12 [1,4,6,0,8,9,7,0,2,0,3] [] [] t126529 = true := by
  dsimp only [t126529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163990_ok,t163991_ok,t163992_ok,t163993_ok]
  decide +kernel
def t126528 : CertTree := (.branch false t163986 [(3,t163987),(7,t163988),(9,t163989)])
theorem t126528_ok : checkTreeNode 12 85 12 [1,4,6,0,9,7,8,0,2,0,3] [] [] t126528 = true := by
  dsimp only [t126528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163986_ok,t163987_ok,t163988_ok,t163989_ok]
  decide +kernel
def t126527 : CertTree := (.branch false t163982 [(3,t163983),(7,t163984),(9,t163985)])
theorem t126527_ok : checkTreeNode 12 85 12 [1,4,6,0,8,7,9,0,2,0,3] [] [] t126527 = true := by
  dsimp only [t126527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163982_ok,t163983_ok,t163984_ok,t163985_ok]
  decide +kernel
def t126526 : CertTree := (.branch false t163978 [(3,t163979),(7,t163980),(9,t163981)])
theorem t126526_ok : checkTreeNode 12 85 12 [1,4,6,0,7,9,8,0,2,0,3] [] [] t126526 = true := by
  dsimp only [t126526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163978_ok,t163979_ok,t163980_ok,t163981_ok]
  decide +kernel
def t126525 : CertTree := (.branch false t163974 [(3,t163975),(7,t163976),(9,t163977)])
theorem t126525_ok : checkTreeNode 12 85 12 [1,4,6,0,7,8,9,0,2,0,3] [] [] t126525 = true := by
  dsimp only [t126525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163974_ok,t163975_ok,t163976_ok,t163977_ok]
  decide +kernel
def t126501 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t126501_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,11,2,7,5] [] [] t126501 = true := by
  decide +kernel
def t126500 : CertTree := (.advance 9 11 t163945)
theorem t126500_ok : checkTreeNode 12 85 12 [1,3,0,11,8,10,6,0,2,7,5] [] [] t126500 = true := by
  dsimp only [t126500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163945_ok]
  decide +kernel
def t126499 : CertTree := (.conflictDup 1 3 8 11)
theorem t126499_ok : checkTreeNode 12 85 12 [1,3,11,0,8,10,6,0,2,7,5] [] [] t126499 = true := by
  decide +kernel
def t126498 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t126498_ok : checkTreeNode 12 85 12 [1,3,0,0,8,10,6,0,2,7,5] [11] [] t126498 = true := by
  decide +kernel
def t126497 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t126497_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,11,2,7,5] [] [] t126497 = true := by
  decide +kernel
def t126496 : CertTree := (.advance 9 11 t163944)
theorem t126496_ok : checkTreeNode 12 85 12 [1,3,0,10,8,11,6,0,2,7,5] [] [] t126496 = true := by
  dsimp only [t126496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163944_ok]
  decide +kernel
def t126495 : CertTree := (.conflictDup 1 3 8 11)
theorem t126495_ok : checkTreeNode 12 85 12 [1,3,11,10,8,0,6,0,2,7,5] [] [] t126495 = true := by
  decide +kernel
def t126494 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126494_ok : checkTreeNode 12 85 12 [1,3,0,10,8,0,6,0,2,7,5] [11] [] t126494 = true := by
  decide +kernel
def t126493 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t126493_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,11,2,7,5] [] [] t126493 = true := by
  decide +kernel
def t126492 : CertTree := (.advance 9 11 t163943)
theorem t126492_ok : checkTreeNode 12 85 12 [1,3,0,8,11,10,6,0,2,7,5] [] [] t126492 = true := by
  dsimp only [t126492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163943_ok]
  decide +kernel
def t126491 : CertTree := (.conflictDup 1 3 8 11)
theorem t126491_ok : checkTreeNode 12 85 12 [1,3,11,8,0,10,6,0,2,7,5] [] [] t126491 = true := by
  decide +kernel
def t126490 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t126490_ok : checkTreeNode 12 85 12 [1,3,0,8,0,10,6,0,2,7,5] [11] [] t126490 = true := by
  decide +kernel
def t126489 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t126489_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,11,2,7,5] [] [] t126489 = true := by
  decide +kernel
def t126488 : CertTree := (.advance 9 11 t163942)
theorem t126488_ok : checkTreeNode 12 85 12 [1,3,0,8,10,11,6,0,2,7,5] [] [] t126488 = true := by
  dsimp only [t126488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163942_ok]
  decide +kernel
def t126487 : CertTree := (.conflictDup 1 3 8 11)
theorem t126487_ok : checkTreeNode 12 85 12 [1,3,11,8,10,0,6,0,2,7,5] [] [] t126487 = true := by
  decide +kernel
def t126486 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126486_ok : checkTreeNode 12 85 12 [1,3,0,8,10,0,6,0,2,7,5] [11] [] t126486 = true := by
  decide +kernel
def t126485 : CertTree := (.branch false t163939 [(2,t163940),(7,t163941)])
theorem t126485_ok : checkTreeNode 12 85 12 [1,3,0,10,8,7,6,0,2,9,5] [] [] t126485 = true := by
  dsimp only [t126485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163939_ok,t163940_ok,t163941_ok]
  decide +kernel
def t126484 : CertTree := (.branch false t163936 [(2,t163937),(7,t163938)])
theorem t126484_ok : checkTreeNode 12 85 12 [1,3,0,8,10,7,6,0,2,9,5] [] [] t126484 = true := by
  dsimp only [t126484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163936_ok,t163937_ok,t163938_ok]
  decide +kernel
def t126483 : CertTree := (.conflictDup 7 9 9 11)
theorem t126483_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,6,11,2,8,5] [] [] t126483 = true := by
  decide +kernel
def t126482 : CertTree := (.branch false t163933 [(2,t163934),(7,t163935)])
theorem t126482_ok : checkTreeNode 12 85 12 [1,3,0,9,7,11,6,0,2,8,5] [] [] t126482 = true := by
  dsimp only [t126482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163933_ok,t163934_ok,t163935_ok]
  decide +kernel
def t126481 : CertTree := (.conflictDup 0 3 8 11)
theorem t126481_ok : checkTreeNode 12 85 12 [1,3,11,9,7,0,6,0,2,8,5] [] [] t126481 = true := by
  decide +kernel
def t126480 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126480_ok : checkTreeNode 12 85 12 [1,3,0,9,7,0,6,0,2,8,5] [11] [] t126480 = true := by
  decide +kernel
def t126479 : CertTree := (.conflictDup 7 9 9 11)
theorem t126479_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,6,11,2,8,5] [] [] t126479 = true := by
  decide +kernel
def t126478 : CertTree := (.branch false t163930 [(2,t163931),(7,t163932)])
theorem t126478_ok : checkTreeNode 12 85 12 [1,3,0,7,9,11,6,0,2,8,5] [] [] t126478 = true := by
  dsimp only [t126478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163930_ok,t163931_ok,t163932_ok]
  decide +kernel
def t126477 : CertTree := (.conflictDup 0 3 8 11)
theorem t126477_ok : checkTreeNode 12 85 12 [1,3,11,7,9,0,6,0,2,8,5] [] [] t126477 = true := by
  decide +kernel
def t126476 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t126476_ok : checkTreeNode 12 85 12 [1,3,0,7,9,0,6,0,2,8,5] [11] [] t126476 = true := by
  decide +kernel
def t89514 : CertTree := (.advance 0 3 t126530)
theorem t89514_ok : checkTreeNode 12 85 11 [1,4,6,0,9,8,7,0,2,0,3] [] [] t89514 = true := by
  dsimp only [t89514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126530_ok]
  decide +kernel
def t89513 : CertTree := (.advance 0 3 t126529)
theorem t89513_ok : checkTreeNode 12 85 11 [1,4,6,0,8,9,7,0,2,0,3] [] [] t89513 = true := by
  dsimp only [t89513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126529_ok]
  decide +kernel
def t89512 : CertTree := (.advance 0 3 t126528)
theorem t89512_ok : checkTreeNode 12 85 11 [1,4,6,0,9,7,8,0,2,0,3] [] [] t89512 = true := by
  dsimp only [t89512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126528_ok]
  decide +kernel
def t89511 : CertTree := (.advance 0 3 t126527)
theorem t89511_ok : checkTreeNode 12 85 11 [1,4,6,0,8,7,9,0,2,0,3] [] [] t89511 = true := by
  dsimp only [t89511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126527_ok]
  decide +kernel
def t89510 : CertTree := (.advance 0 3 t126526)
theorem t89510_ok : checkTreeNode 12 85 11 [1,4,6,0,7,9,8,0,2,0,3] [] [] t89510 = true := by
  dsimp only [t89510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126526_ok]
  decide +kernel
def t89509 : CertTree := (.advance 0 3 t126525)
theorem t89509_ok : checkTreeNode 12 85 11 [1,4,6,0,7,8,9,0,2,0,3] [] [] t89509 = true := by
  dsimp only [t89509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126525_ok]
  decide +kernel
def t89450 : CertTree := (.conflictDup 7 9 9 11)
theorem t89450_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,10,2,7,5] [] [] t89450 = true := by
  decide +kernel
def t89449 : CertTree := (.branch false t126498 [(2,t126499),(3,t126500),(7,t126501)])
theorem t89449_ok : checkTreeNode 12 85 11 [1,3,0,0,8,10,6,0,2,7,5] [] [] t89449 = true := by
  dsimp only [t89449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126498_ok,t126499_ok,t126500_ok,t126501_ok]
  decide +kernel
def t89448 : CertTree := (.branch false t126494 [(2,t126495),(5,t126496),(7,t126497)])
theorem t89448_ok : checkTreeNode 12 85 11 [1,3,0,10,8,0,6,0,2,7,5] [] [] t89448 = true := by
  dsimp only [t89448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126494_ok,t126495_ok,t126496_ok,t126497_ok]
  decide +kernel
def t89447 : CertTree := (.conflictDup 0 3 8 11)
theorem t89447_ok : checkTreeNode 12 85 11 [1,3,10,0,8,0,6,0,2,7,5] [] [] t89447 = true := by
  decide +kernel
def t89446 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t89446_ok : checkTreeNode 12 85 11 [1,3,0,0,8,0,6,0,2,7,5] [10] [] t89446 = true := by
  decide +kernel
def t89445 : CertTree := (.conflictDup 7 9 9 11)
theorem t89445_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,10,2,7,5] [] [] t89445 = true := by
  decide +kernel
def t89444 : CertTree := (.branch false t126490 [(2,t126491),(4,t126492),(7,t126493)])
theorem t89444_ok : checkTreeNode 12 85 11 [1,3,0,8,0,10,6,0,2,7,5] [] [] t89444 = true := by
  dsimp only [t89444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126490_ok,t126491_ok,t126492_ok,t126493_ok]
  decide +kernel
def t89443 : CertTree := (.branch false t126486 [(2,t126487),(5,t126488),(7,t126489)])
theorem t89443_ok : checkTreeNode 12 85 11 [1,3,0,8,10,0,6,0,2,7,5] [] [] t89443 = true := by
  dsimp only [t89443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126486_ok,t126487_ok,t126488_ok,t126489_ok]
  decide +kernel
def t89442 : CertTree := (.conflictDup 0 3 8 11)
theorem t89442_ok : checkTreeNode 12 85 11 [1,3,10,8,0,0,6,0,2,7,5] [] [] t89442 = true := by
  decide +kernel
def t89441 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t89441_ok : checkTreeNode 12 85 11 [1,3,0,8,0,0,6,0,2,7,5] [10] [] t89441 = true := by
  decide +kernel
def t89440 : CertTree := (.conflictDup 6 8 8 11)
theorem t89440_ok : checkTreeNode 12 85 11 [1,3,0,0,8,7,6,10,2,9,5] [] [] t89440 = true := by
  decide +kernel
def t89439 : CertTree := (.advance 8 10 t126485)
theorem t89439_ok : checkTreeNode 12 85 11 [1,3,0,10,8,7,6,0,2,9,5] [] [] t89439 = true := by
  dsimp only [t89439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126485_ok]
  decide +kernel
def t89438 : CertTree := (.conflictDup 0 3 9 11)
theorem t89438_ok : checkTreeNode 12 85 11 [1,3,10,0,8,7,6,0,2,9,5] [] [] t89438 = true := by
  decide +kernel
def t89437 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t89437_ok : checkTreeNode 12 85 11 [1,3,0,0,8,7,6,0,2,9,5] [10] [] t89437 = true := by
  decide +kernel
def t89436 : CertTree := (.conflictDup 4 6 9 11)
theorem t89436_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,0,2,10,5] [] [] t89436 = true := by
  decide +kernel
def t89435 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89435_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,10,2,0,5] [] [] t89435 = true := by
  decide +kernel
def t89434 : CertTree := (.conflictDup 1 3 5 7)
theorem t89434_ok : checkTreeNode 12 85 11 [1,3,10,9,8,7,6,0,2,0,5] [] [] t89434 = true := by
  decide +kernel
def t89433 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89433_ok : checkTreeNode 12 85 11 [1,3,0,9,8,7,6,0,2,0,5] [10] [] t89433 = true := by
  decide +kernel
def t89432 : CertTree := (.conflictDup 6 8 8 11)
theorem t89432_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,6,10,2,9,5] [] [] t89432 = true := by
  decide +kernel
def t89431 : CertTree := (.advance 8 10 t126484)
theorem t89431_ok : checkTreeNode 12 85 11 [1,3,0,8,10,7,6,0,2,9,5] [] [] t89431 = true := by
  dsimp only [t89431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126484_ok]
  decide +kernel
def t89430 : CertTree := (.conflictDup 0 3 9 11)
theorem t89430_ok : checkTreeNode 12 85 11 [1,3,10,8,0,7,6,0,2,9,5] [] [] t89430 = true := by
  decide +kernel
def t89429 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t89429_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,6,0,2,9,5] [10] [] t89429 = true := by
  decide +kernel
def t89428 : CertTree := (.conflictDup 3 5 8 11)
theorem t89428_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,0,2,10,5] [] [] t89428 = true := by
  decide +kernel
def t89427 : CertTree := (.conflictDup 4 6 6 8)
theorem t89427_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,10,2,0,5] [] [] t89427 = true := by
  decide +kernel
def t89426 : CertTree := (.conflictDup 1 3 5 7)
theorem t89426_ok : checkTreeNode 12 85 11 [1,3,10,8,9,7,6,0,2,0,5] [] [] t89426 = true := by
  decide +kernel
def t89425 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89425_ok : checkTreeNode 12 85 11 [1,3,0,8,9,7,6,0,2,0,5] [10] [] t89425 = true := by
  decide +kernel
def t89424 : CertTree := (.branch false t126480 [(2,t126481),(5,t126482),(7,t126483)])
theorem t89424_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,6,0,2,8,5] [] [] t89424 = true := by
  dsimp only [t89424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126480_ok,t126481_ok,t126482_ok,t126483_ok]
  decide +kernel
def t89423 : CertTree := (.conflictDup 4 6 9 11)
theorem t89423_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,0,2,10,5] [] [] t89423 = true := by
  decide +kernel
def t89422 : CertTree := (.conflictDup 3 5 6 8)
theorem t89422_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,10,2,0,5] [] [] t89422 = true := by
  decide +kernel
def t89421 : CertTree := (.conflictDup 0 3 5 7)
theorem t89421_ok : checkTreeNode 12 85 11 [1,3,10,9,7,8,6,0,2,0,5] [] [] t89421 = true := by
  decide +kernel
def t89420 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89420_ok : checkTreeNode 12 85 11 [1,3,0,9,7,8,6,0,2,0,5] [10] [] t89420 = true := by
  decide +kernel
def t89419 : CertTree := (.conflictDup 6 8 8 11)
theorem t89419_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,6,10,2,9,5] [] [] t89419 = true := by
  decide +kernel
def t89418 : CertTree := (.conflictDup 5 7 8 11)
theorem t89418_ok : checkTreeNode 12 85 11 [1,3,0,8,7,10,6,0,2,9,5] [] [] t89418 = true := by
  decide +kernel
def t89417 : CertTree := (.conflictDup 0 3 9 11)
theorem t89417_ok : checkTreeNode 12 85 11 [1,3,10,8,7,0,6,0,2,9,5] [] [] t89417 = true := by
  decide +kernel
def t89416 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89416_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,6,0,2,9,5] [10] [] t89416 = true := by
  decide +kernel
def t89415 : CertTree := (.branch false t126476 [(2,t126477),(5,t126478),(7,t126479)])
theorem t89415_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,6,0,2,8,5] [] [] t89415 = true := by
  dsimp only [t89415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126476_ok,t126477_ok,t126478_ok,t126479_ok]
  decide +kernel
def t89414 : CertTree := (.conflictDup 4 6 8 11)
theorem t89414_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,0,2,10,5] [] [] t89414 = true := by
  decide +kernel
def t89413 : CertTree := (.conflictDup 3 5 6 8)
theorem t89413_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,10,2,0,5] [] [] t89413 = true := by
  decide +kernel
def t89412 : CertTree := (.conflictDup 0 3 5 7)
theorem t89412_ok : checkTreeNode 12 85 11 [1,3,10,7,9,8,6,0,2,0,5] [] [] t89412 = true := by
  decide +kernel
def t89411 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89411_ok : checkTreeNode 12 85 11 [1,3,0,7,9,8,6,0,2,0,5] [10] [] t89411 = true := by
  decide +kernel
def t89410 : CertTree := (.conflictDup 6 8 8 11)
theorem t89410_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,6,10,2,9,5] [] [] t89410 = true := by
  decide +kernel
def t89409 : CertTree := (.conflictDup 5 7 8 11)
theorem t89409_ok : checkTreeNode 12 85 11 [1,3,0,7,8,10,6,0,2,9,5] [] [] t89409 = true := by
  decide +kernel
def t89408 : CertTree := (.conflictDup 0 3 9 11)
theorem t89408_ok : checkTreeNode 12 85 11 [1,3,10,7,8,0,6,0,2,9,5] [] [] t89408 = true := by
  decide +kernel
def t89407 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89407_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,6,0,2,9,5] [10] [] t89407 = true := by
  decide +kernel
def t53634 : CertTree := (.conflictDup 0 3 8 10)
theorem t53634_ok : checkTreeNode 12 85 10 [1,4,6,0,0,8,7,0,2,9,3] [] [] t53634 = true := by
  decide +kernel
def t53633 : CertTree := (.conflictDup 0 3 7 9)
theorem t53633_ok : checkTreeNode 12 85 10 [1,4,6,0,0,8,7,9,2,0,3] [] [] t53633 = true := by
  decide +kernel
def t53632 : CertTree := (.advance 1 3 t89514)
theorem t53632_ok : checkTreeNode 12 85 10 [1,4,6,0,9,8,7,0,2,0,3] [] [] t53632 = true := by
  dsimp only [t53632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89514_ok]
  decide +kernel
def t53631 : CertTree := (.conflictDup 2 4 5 7)
theorem t53631_ok : checkTreeNode 12 85 10 [1,4,6,9,0,8,7,0,2,0,3] [] [] t53631 = true := by
  decide +kernel
def t53630 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t53630_ok : checkTreeNode 12 85 10 [1,4,6,0,0,8,7,0,2,0,3] [9] [] t53630 = true := by
  decide +kernel
def t53629 : CertTree := (.conflictDup 0 3 8 10)
theorem t53629_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,7,0,2,9,3] [] [] t53629 = true := by
  decide +kernel
def t53628 : CertTree := (.conflictDup 0 3 7 9)
theorem t53628_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,7,9,2,0,3] [] [] t53628 = true := by
  decide +kernel
def t53627 : CertTree := (.advance 1 3 t89513)
theorem t53627_ok : checkTreeNode 12 85 10 [1,4,6,0,8,9,7,0,2,0,3] [] [] t53627 = true := by
  dsimp only [t53627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89513_ok]
  decide +kernel
def t53626 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53626_ok : checkTreeNode 12 85 10 [1,4,6,9,8,0,7,0,2,0,3] [] [] t53626 = true := by
  decide +kernel
def t53625 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53625_ok : checkTreeNode 12 85 10 [1,4,6,0,8,0,7,0,2,0,3] [9] [] t53625 = true := by
  decide +kernel
def t53624 : CertTree := (.conflictDup 0 3 8 10)
theorem t53624_ok : checkTreeNode 12 85 10 [1,4,6,0,0,7,8,0,2,9,3] [] [] t53624 = true := by
  decide +kernel
def t53623 : CertTree := (.conflictDup 0 3 7 9)
theorem t53623_ok : checkTreeNode 12 85 10 [1,4,6,0,0,7,8,9,2,0,3] [] [] t53623 = true := by
  decide +kernel
def t53622 : CertTree := (.advance 1 3 t89512)
theorem t53622_ok : checkTreeNode 12 85 10 [1,4,6,0,9,7,8,0,2,0,3] [] [] t53622 = true := by
  dsimp only [t53622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89512_ok]
  decide +kernel
def t53621 : CertTree := (.conflictDup 2 4 5 7)
theorem t53621_ok : checkTreeNode 12 85 10 [1,4,6,9,0,7,8,0,2,0,3] [] [] t53621 = true := by
  decide +kernel
def t53620 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t53620_ok : checkTreeNode 12 85 10 [1,4,6,0,0,7,8,0,2,0,3] [9] [] t53620 = true := by
  decide +kernel
def t53619 : CertTree := (.conflictDup 0 3 8 10)
theorem t53619_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,0,2,9,3] [] [] t53619 = true := by
  decide +kernel
def t53618 : CertTree := (.conflictDup 0 3 7 9)
theorem t53618_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,9,2,0,3] [] [] t53618 = true := by
  decide +kernel
def t53617 : CertTree := (.advance 1 3 t89511)
theorem t53617_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,9,0,2,0,3] [] [] t53617 = true := by
  dsimp only [t53617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89511_ok]
  decide +kernel
def t53616 : CertTree := (.conflictDup 2 4 4 6)
theorem t53616_ok : checkTreeNode 12 85 10 [1,4,6,9,8,7,0,0,2,0,3] [] [] t53616 = true := by
  decide +kernel
def t53615 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t53615_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,0,2,0,3] [9] [] t53615 = true := by
  decide +kernel
def t53614 : CertTree := (.conflictDup 0 3 8 10)
theorem t53614_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,8,0,2,9,3] [] [] t53614 = true := by
  decide +kernel
def t53613 : CertTree := (.conflictDup 0 3 7 9)
theorem t53613_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,8,9,2,0,3] [] [] t53613 = true := by
  decide +kernel
def t53612 : CertTree := (.advance 1 3 t89510)
theorem t53612_ok : checkTreeNode 12 85 10 [1,4,6,0,7,9,8,0,2,0,3] [] [] t53612 = true := by
  dsimp only [t53612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89510_ok]
  decide +kernel
def t53611 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53611_ok : checkTreeNode 12 85 10 [1,4,6,9,7,0,8,0,2,0,3] [] [] t53611 = true := by
  decide +kernel
def t53610 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t53610_ok : checkTreeNode 12 85 10 [1,4,6,0,7,0,8,0,2,0,3] [9] [] t53610 = true := by
  decide +kernel
def t53609 : CertTree := (.conflictDup 0 3 8 10)
theorem t53609_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,0,2,9,3] [] [] t53609 = true := by
  decide +kernel
def t53608 : CertTree := (.conflictDup 0 3 7 9)
theorem t53608_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,9,2,0,3] [] [] t53608 = true := by
  decide +kernel
def t53607 : CertTree := (.advance 1 3 t89509)
theorem t53607_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,9,0,2,0,3] [] [] t53607 = true := by
  dsimp only [t53607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89509_ok]
  decide +kernel
def t53606 : CertTree := (.conflictDup 2 4 4 6)
theorem t53606_ok : checkTreeNode 12 85 10 [1,4,6,9,7,8,0,0,2,0,3] [] [] t53606 = true := by
  decide +kernel
def t53605 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t53605_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,0,2,0,3] [9] [] t53605 = true := by
  decide +kernel
def t53436 : CertTree := (.branch false t89446 [(2,t89447),(3,t89448),(5,t89449),(7,t89450)])
theorem t53436_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,6,0,2,7,5] [] [] t53436 = true := by
  dsimp only [t53436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89446_ok,t89447_ok,t89448_ok,t89449_ok,t89450_ok]
  decide +kernel
def t53435 : CertTree := (.branch false t89441 [(2,t89442),(4,t89443),(5,t89444),(7,t89445)])
theorem t53435_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,6,0,2,7,5] [] [] t53435 = true := by
  dsimp only [t53435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89441_ok,t89442_ok,t89443_ok,t89444_ok,t89445_ok]
  decide +kernel
def t53434 : CertTree := (.branch false t89437 [(2,t89438),(3,t89439),(7,t89440)])
theorem t53434_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,0,2,9,5] [] [] t53434 = true := by
  dsimp only [t53434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89437_ok,t89438_ok,t89439_ok,t89440_ok]
  decide +kernel
def t53433 : CertTree := (.conflictDup 4 6 6 8)
theorem t53433_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,9,2,0,5] [] [] t53433 = true := by
  decide +kernel
def t53432 : CertTree := (.branch false t89433 [(2,t89434),(7,t89435),(9,t89436)])
theorem t53432_ok : checkTreeNode 12 85 10 [1,3,0,9,8,7,6,0,2,0,5] [] [] t53432 = true := by
  dsimp only [t53432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89433_ok,t89434_ok,t89435_ok,t89436_ok]
  decide +kernel
def t53431 : CertTree := (.conflictDup 0 3 5 7)
theorem t53431_ok : checkTreeNode 12 85 10 [1,3,9,0,8,7,6,0,2,0,5] [] [] t53431 = true := by
  decide +kernel
def t53430 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53430_ok : checkTreeNode 12 85 10 [1,3,0,0,8,7,6,0,2,0,5] [9] [] t53430 = true := by
  decide +kernel
def t53429 : CertTree := (.branch false t89429 [(2,t89430),(4,t89431),(7,t89432)])
theorem t53429_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,0,2,9,5] [] [] t53429 = true := by
  dsimp only [t53429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89429_ok,t89430_ok,t89431_ok,t89432_ok]
  decide +kernel
def t53428 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53428_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,9,2,0,5] [] [] t53428 = true := by
  decide +kernel
def t53427 : CertTree := (.branch false t89425 [(2,t89426),(7,t89427),(9,t89428)])
theorem t53427_ok : checkTreeNode 12 85 10 [1,3,0,8,9,7,6,0,2,0,5] [] [] t53427 = true := by
  dsimp only [t53427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89425_ok,t89426_ok,t89427_ok,t89428_ok]
  decide +kernel
def t53426 : CertTree := (.conflictDup 0 3 5 7)
theorem t53426_ok : checkTreeNode 12 85 10 [1,3,9,8,0,7,6,0,2,0,5] [] [] t53426 = true := by
  decide +kernel
def t53425 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53425_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,6,0,2,0,5] [9] [] t53425 = true := by
  decide +kernel
def t53424 : CertTree := (.conflictDup 6 8 8 11)
theorem t53424_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,9,2,8,5] [] [] t53424 = true := by
  decide +kernel
def t53423 : CertTree := (.conflictDup 5 7 8 11)
theorem t53423_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,6,0,2,8,5] [] [] t53423 = true := by
  decide +kernel
def t53422 : CertTree := (.advance 8 10 t89424)
theorem t53422_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,6,0,2,8,5] [] [] t53422 = true := by
  dsimp only [t53422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89424_ok]
  decide +kernel
def t53421 : CertTree := (.conflictDup 0 3 9 11)
theorem t53421_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,6,0,2,8,5] [] [] t53421 = true := by
  decide +kernel
def t53420 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t53420_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,6,0,2,8,5] [9] [] t53420 = true := by
  decide +kernel
def t53419 : CertTree := (.conflictDup 5 7 9 11)
theorem t53419_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,0,2,9,5] [] [] t53419 = true := by
  decide +kernel
def t53418 : CertTree := (.conflictDup 4 6 6 8)
theorem t53418_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,9,2,0,5] [] [] t53418 = true := by
  decide +kernel
def t53417 : CertTree := (.branch false t89420 [(2,t89421),(7,t89422),(9,t89423)])
theorem t53417_ok : checkTreeNode 12 85 10 [1,3,0,9,7,8,6,0,2,0,5] [] [] t53417 = true := by
  dsimp only [t53417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89420_ok,t89421_ok,t89422_ok,t89423_ok]
  decide +kernel
def t53416 : CertTree := (.dual 40 [(1,p 0xb96a4972d0712830941478e41872083902),(4,p 0xb96a4932507162106),(4,p 0xb96a4932107162106)] [])
theorem t53416_ok : checkTreeNode 12 85 10 [1,3,9,0,7,8,6,0,2,0,5] [] [] t53416 = true := by
  decide +kernel
def t53415 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t53415_ok : checkTreeNode 12 85 10 [1,3,0,0,7,8,6,0,2,0,5] [9] [] t53415 = true := by
  decide +kernel
def t53414 : CertTree := (.branch false t89416 [(2,t89417),(5,t89418),(7,t89419)])
theorem t53414_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,0,2,9,5] [] [] t53414 = true := by
  dsimp only [t53414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89416_ok,t89417_ok,t89418_ok,t89419_ok]
  decide +kernel
def t53413 : CertTree := (.conflictDup 3 5 6 8)
theorem t53413_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,9,2,0,5] [] [] t53413 = true := by
  decide +kernel
def t53412 : CertTree := (.conflictDup 3 5 5 7)
theorem t53412_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,6,0,2,0,5] [] [] t53412 = true := by
  decide +kernel
def t53411 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53411_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,6,0,2,0,5] [] [] t53411 = true := by
  decide +kernel
def t53410 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53410_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,6,0,2,0,5] [9] [] t53410 = true := by
  decide +kernel
def t53409 : CertTree := (.conflictDup 6 8 8 11)
theorem t53409_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,9,2,8,5] [] [] t53409 = true := by
  decide +kernel
def t53408 : CertTree := (.conflictDup 5 7 8 11)
theorem t53408_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,6,0,2,8,5] [] [] t53408 = true := by
  decide +kernel
def t53407 : CertTree := (.advance 8 10 t89415)
theorem t53407_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,6,0,2,8,5] [] [] t53407 = true := by
  dsimp only [t53407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89415_ok]
  decide +kernel
def t53406 : CertTree := (.conflictDup 0 3 9 11)
theorem t53406_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,6,0,2,8,5] [] [] t53406 = true := by
  decide +kernel
def t53405 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t53405_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,6,0,2,8,5] [9] [] t53405 = true := by
  decide +kernel
def t53404 : CertTree := (.conflictDup 5 7 9 11)
theorem t53404_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,0,2,9,5] [] [] t53404 = true := by
  decide +kernel
def t53403 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t53403_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,9,2,0,5] [] [] t53403 = true := by
  decide +kernel
def t53402 : CertTree := (.branch false t89411 [(2,t89412),(7,t89413),(9,t89414)])
theorem t53402_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,6,0,2,0,5] [] [] t53402 = true := by
  dsimp only [t53402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89411_ok,t89412_ok,t89413_ok,t89414_ok]
  decide +kernel
def t53401 : CertTree := (.dual 9998 [(227,p 0xb96a4972d0716831320a40e51872883942),(1137,p 0x172d49264a0e21061e2948),(454,p 0xb96a49121071a2948)] [])
theorem t53401_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,6,0,2,0,5] [] [] t53401 = true := by
  decide +kernel
def t53400 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t53400_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,6,0,2,0,5] [9] [] t53400 = true := by
  decide +kernel
def t53399 : CertTree := (.branch false t89407 [(2,t89408),(5,t89409),(7,t89410)])
theorem t53399_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,0,2,9,5] [] [] t53399 = true := by
  dsimp only [t53399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89407_ok,t89408_ok,t89409_ok,t89410_ok]
  decide +kernel
def t53398 : CertTree := (.conflictDup 3 5 6 8)
theorem t53398_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,9,2,0,5] [] [] t53398 = true := by
  decide +kernel
def t53397 : CertTree := (.conflictDup 3 5 5 7)
theorem t53397_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,6,0,2,0,5] [] [] t53397 = true := by
  decide +kernel
def t53396 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t53396_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,6,0,2,0,5] [] [] t53396 = true := by
  decide +kernel
def t53395 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t53395_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,6,0,2,0,5] [9] [] t53395 = true := by
  decide +kernel
def t28546 : CertTree := (.conflictDup 0 3 9 11)
theorem t28546_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,7,0,2,8,3] [] [] t28546 = true := by
  decide +kernel
def t28545 : CertTree := (.conflictDup 1 3 7 9)
theorem t28545_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,7,8,2,0,3] [] [] t28545 = true := by
  decide +kernel
def t28544 : CertTree := (.branch false t53630 [(3,t53631),(4,t53632),(7,t53633),(9,t53634)])
theorem t28544_ok : checkTreeNode 12 85 9 [1,4,6,0,0,8,7,0,2,0,3] [] [] t28544 = true := by
  dsimp only [t28544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53630_ok,t53631_ok,t53632_ok,t53633_ok,t53634_ok]
  decide +kernel
def t28543 : CertTree := (.branch false t53625 [(3,t53626),(5,t53627),(7,t53628),(9,t53629)])
theorem t28543_ok : checkTreeNode 12 85 9 [1,4,6,0,8,0,7,0,2,0,3] [] [] t28543 = true := by
  dsimp only [t28543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53625_ok,t53626_ok,t53627_ok,t53628_ok,t53629_ok]
  decide +kernel
def t28542 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28542_ok : checkTreeNode 12 85 9 [1,4,6,8,0,0,7,0,2,0,3] [] [] t28542 = true := by
  decide +kernel
def t28541 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t28541_ok : checkTreeNode 12 85 9 [1,4,6,0,0,0,7,0,2,0,3] [8] [] t28541 = true := by
  decide +kernel
def t28540 : CertTree := (.conflictDup 0 3 9 11)
theorem t28540_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,0,2,8,3] [] [] t28540 = true := by
  decide +kernel
def t28539 : CertTree := (.conflictDup 1 3 7 9)
theorem t28539_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,8,2,0,3] [] [] t28539 = true := by
  decide +kernel
def t28538 : CertTree := (.branch false t53620 [(3,t53621),(4,t53622),(7,t53623),(9,t53624)])
theorem t28538_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,8,0,2,0,3] [] [] t28538 = true := by
  dsimp only [t28538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53620_ok,t53621_ok,t53622_ok,t53623_ok,t53624_ok]
  decide +kernel
def t28537 : CertTree := (.branch false t53615 [(3,t53616),(6,t53617),(7,t53618),(9,t53619)])
theorem t28537_ok : checkTreeNode 12 85 9 [1,4,6,0,8,7,0,0,2,0,3] [] [] t28537 = true := by
  dsimp only [t28537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53615_ok,t53616_ok,t53617_ok,t53618_ok,t53619_ok]
  decide +kernel
def t28536 : CertTree := (.dual 10000 [(94,p 0x172d492e992730f1ca40e51862883142),(1132,p 0x5cb524ba641cc3c62902946),(661,p 0x2e5a924511ce61a2948)] [])
theorem t28536_ok : checkTreeNode 12 85 9 [1,4,6,8,0,7,0,0,2,0,3] [] [] t28536 = true := by
  decide +kernel
def t28535 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t28535_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,0,2,0,3] [8] [] t28535 = true := by
  decide +kernel
def t28534 : CertTree := (.conflictDup 0 3 9 11)
theorem t28534_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,0,2,8,3] [] [] t28534 = true := by
  decide +kernel
def t28533 : CertTree := (.conflictDup 1 3 7 9)
theorem t28533_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,8,2,0,3] [] [] t28533 = true := by
  decide +kernel
def t28532 : CertTree := (.branch false t53610 [(3,t53611),(5,t53612),(7,t53613),(9,t53614)])
theorem t28532_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,8,0,2,0,3] [] [] t28532 = true := by
  dsimp only [t28532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53610_ok,t53611_ok,t53612_ok,t53613_ok,t53614_ok]
  decide +kernel
def t28531 : CertTree := (.branch false t53605 [(3,t53606),(6,t53607),(7,t53608),(9,t53609)])
theorem t28531_ok : checkTreeNode 12 85 9 [1,4,6,0,7,8,0,0,2,0,3] [] [] t28531 = true := by
  dsimp only [t28531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53605_ok,t53606_ok,t53607_ok,t53608_ok,t53609_ok]
  decide +kernel
def t28530 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t28530_ok : checkTreeNode 12 85 9 [1,4,6,8,7,0,0,0,2,0,3] [] [] t28530 = true := by
  decide +kernel
def t28529 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c831478c41852082902),(1,p 0x2e5a925d344731468a41842082102),(2,p 0x2e5a925d144731468841842082102),(3,p 0x2e5a924513c63142908),(1,p 0x16a5113c63182108)] [])
theorem t28529_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,0,2,0,3] [8] [] t28529 = true := by
  decide +kernel
def t28388 : CertTree := (.conflictDup 6 8 8 11)
theorem t28388_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,8,2,7,5] [] [] t28388 = true := by
  decide +kernel
def t28387 : CertTree := (.conflictDup 5 7 8 11)
theorem t28387_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,6,0,2,7,5] [] [] t28387 = true := by
  decide +kernel
def t28386 : CertTree := (.advance 8 10 t53436)
theorem t28386_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,6,0,2,7,5] [] [] t28386 = true := by
  dsimp only [t28386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53436_ok]
  decide +kernel
def t28385 : CertTree := (.advance 8 10 t53435)
theorem t28385_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,6,0,2,7,5] [] [] t28385 = true := by
  dsimp only [t28385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53435_ok]
  decide +kernel
def t28384 : CertTree := (.conflictDup 0 3 9 11)
theorem t28384_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,6,0,2,7,5] [] [] t28384 = true := by
  decide +kernel
def t28383 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t28383_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,6,0,2,7,5] [8] [] t28383 = true := by
  decide +kernel
def t28382 : CertTree := (.conflictDup 5 7 9 11)
theorem t28382_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,0,2,8,5] [] [] t28382 = true := by
  decide +kernel
def t28381 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28381_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,8,2,0,5] [] [] t28381 = true := by
  decide +kernel
def t28380 : CertTree := (.branch false t53430 [(2,t53431),(3,t53432),(7,t53433),(9,t53434)])
theorem t28380_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,6,0,2,0,5] [] [] t28380 = true := by
  dsimp only [t28380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53430_ok,t53431_ok,t53432_ok,t53433_ok,t53434_ok]
  decide +kernel
def t28379 : CertTree := (.branch false t53425 [(2,t53426),(4,t53427),(7,t53428),(9,t53429)])
theorem t28379_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,6,0,2,0,5] [] [] t28379 = true := by
  dsimp only [t28379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53425_ok,t53426_ok,t53427_ok,t53428_ok,t53429_ok]
  decide +kernel
def t28378 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e58841842082102),(1,p 0x2e5a924c841c7962106)] [])
theorem t28378_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,6,0,2,0,5] [] [] t28378 = true := by
  decide +kernel
def t28377 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28377_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,6,0,2,0,5] [8] [] t28377 = true := by
  decide +kernel
def t28376 : CertTree := (.branch false t53420 [(2,t53421),(3,t53422),(5,t53423),(7,t53424)])
theorem t28376_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,0,2,8,5] [] [] t28376 = true := by
  dsimp only [t28376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53420_ok,t53421_ok,t53422_ok,t53423_ok,t53424_ok]
  decide +kernel
def t28375 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t28375_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,8,2,0,5] [] [] t28375 = true := by
  decide +kernel
def t28374 : CertTree := (.branch false t53415 [(2,t53416),(3,t53417),(7,t53418),(9,t53419)])
theorem t28374_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,6,0,2,0,5] [] [] t28374 = true := by
  dsimp only [t28374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53415_ok,t53416_ok,t53417_ok,t53418_ok,t53419_ok]
  decide +kernel
def t28373 : CertTree := (.branch false t53410 [(2,t53411),(5,t53412),(7,t53413),(9,t53414)])
theorem t28373_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,6,0,2,0,5] [] [] t28373 = true := by
  dsimp only [t28373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53410_ok,t53411_ok,t53412_ok,t53413_ok,t53414_ok]
  decide +kernel
def t28372 : CertTree := (.dual 9998 [(263,p 0x172d492a4a0e3c731478a41852082902),(263,p 0x172d492a4a0e3c731458841842082102),(263,p 0x172d49264a0e3c731458841842082102),(1579,p 0x5cb524992838f1cc5162106)] [])
theorem t28372_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,6,0,2,0,5] [] [] t28372 = true := by
  decide +kernel
def t28371 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28371_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,6,0,2,0,5] [8] [] t28371 = true := by
  decide +kernel
def t28370 : CertTree := (.branch false t53405 [(2,t53406),(4,t53407),(5,t53408),(7,t53409)])
theorem t28370_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,0,2,8,5] [] [] t28370 = true := by
  dsimp only [t28370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53405_ok,t53406_ok,t53407_ok,t53408_ok,t53409_ok]
  decide +kernel
def t28369 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t28369_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,8,2,0,5] [] [] t28369 = true := by
  decide +kernel
def t28368 : CertTree := (.branch false t53400 [(2,t53401),(4,t53402),(7,t53403),(9,t53404)])
theorem t28368_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,6,0,2,0,5] [] [] t28368 = true := by
  dsimp only [t28368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53400_ok,t53401_ok,t53402_ok,t53403_ok,t53404_ok]
  decide +kernel
def t28367 : CertTree := (.branch false t53395 [(2,t53396),(5,t53397),(7,t53398),(9,t53399)])
theorem t28367_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,6,0,2,0,5] [] [] t28367 = true := by
  dsimp only [t28367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53395_ok,t53396_ok,t53397_ok,t53398_ok,t53399_ok]
  decide +kernel
def t28366 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28366_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,6,0,2,0,5] [] [] t28366 = true := by
  decide +kernel
def t28365 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28365_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,6,0,2,0,5] [8] [] t28365 = true := by
  decide +kernel
def t14397 : CertTree := (.conflictDup 1 3 9 11)
theorem t14397_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,0,2,7,3] [] [] t14397 = true := by
  decide +kernel
def t14396 : CertTree := (.dual 8 [(1,p 0x2e5a922d482689e68a41842082102),(1,p 0x2d4a1e6962108),(1,p 0x79a294a)] [])
theorem t14396_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,7,2,0,3] [] [] t14396 = true := by
  decide +kernel
def t14395 : CertTree := (.branch false t28541 [(3,t28542),(4,t28543),(5,t28544),(7,t28545),(9,t28546)])
theorem t14395_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,7,0,2,0,3] [] [] t14395 = true := by
  dsimp only [t14395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28541_ok,t28542_ok,t28543_ok,t28544_ok,t28545_ok,t28546_ok]
  decide +kernel
def t14394 : CertTree := (.branch false t28535 [(3,t28536),(4,t28537),(6,t28538),(7,t28539),(9,t28540)])
theorem t14394_ok : checkTreeNode 12 85 8 [1,4,6,0,0,7,0,0,2,0,3] [] [] t14394 = true := by
  dsimp only [t14394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28535_ok,t28536_ok,t28537_ok,t28538_ok,t28539_ok,t28540_ok]
  decide +kernel
def t14393 : CertTree := (.branch false t28529 [(3,t28530),(5,t28531),(6,t28532),(7,t28533),(9,t28534)])
theorem t14393_ok : checkTreeNode 12 85 8 [1,4,6,0,7,0,0,0,2,0,3] [] [] t14393 = true := by
  dsimp only [t14393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28529_ok,t28530_ok,t28531_ok,t28532_ok,t28533_ok,t28534_ok]
  decide +kernel
def t14392 : CertTree := (.dual 10001 [(263,p 0x2e5a925d74d11ca40c51852882942),(790,p 0xb96a4974d13c62902946),(789,p 0x5cb5248a279a2948)] [])
theorem t14392_ok : checkTreeNode 12 85 8 [1,4,6,7,0,0,0,0,2,0,3] [] [] t14392 = true := by
  decide +kernel
def t14391 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a278c41852082902),(1,p 0x5cb524ba689e68a41842082102),(2,p 0x5cb524ba289e68841842082102),(3,p 0x5cb5248a279a2908),(1,p 0xb52889e6962108)] [])
theorem t14391_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,0,2,0,3] [7] [] t14391 = true := by
  decide +kernel
def t14316 : CertTree := (.dual 48 [(2,p 0x5d344f34518828c2),(1,p 0x4d13cd2c418820c2),(2,p 0x4513cd24418820c2),(3,p 0x44f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t14316_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,7,2,6,5] [] [] t14316 = true := by
  decide +kernel
def t14315 : CertTree := (.dual 5 [(1,p 0xa92838f34b24318818c2),(1,p 0x1a59218c6),(1,p 0x6962108)] [])
theorem t14315_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,7,0,2,6,5] [] [] t14315 = true := by
  decide +kernel
def t14314 : CertTree := (.dual 10000 [(3333,p 0x99e39cc3491c318818c2),(3334,p 0x111ce7162108),(3333,p 0x2108)] [])
theorem t14314_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,0,0,2,6,5] [] [] t14314 = true := by
  decide +kernel
def t14313 : CertTree := (.dual 10000 [(3333,p 0x99e68c628b1c318818c2),(3334,p 0x113c63182108),(3333,p 0x39ce)] [])
theorem t14313_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,0,0,2,6,5] [] [] t14313 = true := by
  decide +kernel
def t14312 : CertTree := (.dual 10002 [(1667,p 0xba679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t14312_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,0,0,2,6,5] [] [] t14312 = true := by
  decide +kernel
def t14311 : CertTree := (.conflictDup 0 3 9 11)
theorem t14311_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,0,0,2,6,5] [] [] t14311 = true := by
  decide +kernel
def t14310 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t14310_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,0,0,2,6,5] [7] [] t14310 = true := by
  decide +kernel
def t14309 : CertTree := (.branch false t28383 [(2,t28384),(3,t28385),(4,t28386),(5,t28387),(7,t28388)])
theorem t14309_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,0,2,7,5] [] [] t14309 = true := by
  dsimp only [t14309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28383_ok,t28384_ok,t28385_ok,t28386_ok,t28387_ok,t28388_ok]
  decide +kernel
def t14308 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t14308_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,7,2,0,5] [] [] t14308 = true := by
  decide +kernel
def t14307 : CertTree := (.branch false t28377 [(2,t28378),(3,t28379),(4,t28380),(7,t28381),(9,t28382)])
theorem t14307_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,6,0,2,0,5] [] [] t14307 = true := by
  dsimp only [t14307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28377_ok,t28378_ok,t28379_ok,t28380_ok,t28381_ok,t28382_ok]
  decide +kernel
def t14306 : CertTree := (.branch false t28371 [(2,t28372),(3,t28373),(5,t28374),(7,t28375),(9,t28376)])
theorem t14306_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,6,0,2,0,5] [] [] t14306 = true := by
  dsimp only [t14306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28371_ok,t28372_ok,t28373_ok,t28374_ok,t28375_ok,t28376_ok]
  decide +kernel
def t14305 : CertTree := (.branch false t28365 [(2,t28366),(4,t28367),(5,t28368),(7,t28369),(9,t28370)])
theorem t14305_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,6,0,2,0,5] [] [] t14305 = true := by
  dsimp only [t14305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28365_ok,t28366_ok,t28367_ok,t28368_ok,t28369_ok,t28370_ok]
  decide +kernel
def t14304 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58841842082102),(1,p 0xb96a49325071e7962106)] [])
theorem t14304_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,6,0,2,0,5] [] [] t14304 = true := by
  decide +kernel
def t14303 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t14303_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,6,0,2,0,5] [7] [] t14303 = true := by
  decide +kernel
def t6685 : CertTree := (.branch false t14391 [(3,t14392),(4,t14393),(5,t14394),(6,t14395),(7,t14396),(9,t14397)])
theorem t6685_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,0,0,2,0,3] [] [] t6685 = true := by
  dsimp only [t6685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14391_ok,t14392_ok,t14393_ok,t14394_ok,t14395_ok,t14396_ok,t14397_ok]
  decide +kernel
def t6684 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t6684_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,0,2,0,3] [6] [] t6684 = true := by
  decide +kernel
def t6594 : CertTree := (.branch false t14310 [(2,t14311),(3,t14312),(4,t14313),(5,t14314),(6,t14315),(7,t14316)])
theorem t6594_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,0,2,6,5] [] [] t6594 = true := by
  dsimp only [t6594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14310_ok,t14311_ok,t14312_ok,t14313_ok,t14314_ok,t14315_ok,t14316_ok]
  decide +kernel
def t6593 : CertTree := (.dual 9998 [(312,p 0x5cb5245a905533cd2c418820c2),(938,p 0x5cb5245a904d13cd2c418820c2),(312,p 0x5cb5245a904d13cd24318818c2),(313,p 0x294a1a294a)] [])
theorem t6593_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,0,6,2,0,5] [] [] t6593 = true := by
  decide +kernel
def t6592 : CertTree := (.branch false t14303 [(2,t14304),(3,t14305),(4,t14306),(5,t14307),(7,t14308),(9,t14309)])
theorem t6592_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,6,0,2,0,5] [] [] t6592 = true := by
  dsimp only [t6592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14303_ok,t14304_ok,t14305_ok,t14306_ok,t14307_ok,t14308_ok,t14309_ok]
  decide +kernel
end Pure12L85
