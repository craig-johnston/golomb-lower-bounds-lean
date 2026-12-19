import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t181014 : CertTree := (.conflictDup 4 7 7 10)
theorem t181014_ok : checkTreeNode 12 85 13 [4,1,0,2,12,8,7,11,10,6,3] [] [] t181014 = true := by
  decide +kernel
def t181013 : CertTree := (.conflictDup 0 4 8 11)
theorem t181013_ok : checkTreeNode 12 85 13 [4,1,12,2,0,8,7,11,10,6,3] [] [] t181013 = true := by
  decide +kernel
def t181012 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181012_ok : checkTreeNode 12 85 13 [4,1,0,2,0,8,7,11,10,6,3] [12] [] t181012 = true := by
  decide +kernel
def t181011 : CertTree := (.conflictDup 3 7 7 10)
theorem t181011_ok : checkTreeNode 12 85 13 [4,1,0,2,11,7,8,12,10,6,3] [] [] t181011 = true := by
  decide +kernel
def t181010 : CertTree := (.conflictDup 0 4 8 11)
theorem t181010_ok : checkTreeNode 12 85 13 [4,1,12,2,11,7,8,0,10,6,3] [] [] t181010 = true := by
  decide +kernel
def t181009 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181009_ok : checkTreeNode 12 85 13 [4,1,0,2,11,7,8,0,10,6,3] [12] [] t181009 = true := by
  decide +kernel
def t181008 : CertTree := (.conflictDup 4 7 7 10)
theorem t181008_ok : checkTreeNode 12 85 13 [4,1,0,2,12,7,8,10,11,6,3] [] [] t181008 = true := by
  decide +kernel
def t181007 : CertTree := (.conflictDup 0 3 8 10)
theorem t181007_ok : checkTreeNode 12 85 13 [4,1,12,2,0,7,8,10,11,6,3] [] [] t181007 = true := by
  decide +kernel
def t181006 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181006_ok : checkTreeNode 12 85 13 [4,1,0,2,0,7,8,10,11,6,3] [12] [] t181006 = true := by
  decide +kernel
def t150011 : CertTree := (.conflictDup 5 7 7 9)
theorem t150011_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,10,11,7,6,3] [] [] t150011 = true := by
  decide +kernel
def t150010 : CertTree := (.conflictDup 3 5 8 10)
theorem t150010_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,10,0,7,6,3] [] [] t150010 = true := by
  decide +kernel
def t150009 : CertTree := (.conflictDup 0 3 8 11)
theorem t150009_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,10,0,7,6,3] [] [] t150009 = true := by
  decide +kernel
def t150008 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150008_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,10,0,7,6,3] [11] [] t150008 = true := by
  decide +kernel
def t150007 : CertTree := (.conflictDup 5 7 8 11)
theorem t150007_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,11,7,10,6,3] [] [] t150007 = true := by
  decide +kernel
def t150006 : CertTree := (.conflictDup 4 6 8 11)
theorem t150006_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,0,7,10,6,3] [] [] t150006 = true := by
  decide +kernel
def t150005 : CertTree := (.conflictDup 0 3 8 10)
theorem t150005_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,0,7,10,6,3] [] [] t150005 = true := by
  decide +kernel
def t150004 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t150004_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,0,7,10,6,3] [11] [] t150004 = true := by
  decide +kernel
def t150003 : CertTree := (.conflictDup 6 8 8 10)
theorem t150003_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,10,7,11,6,3] [] [] t150003 = true := by
  decide +kernel
def t150002 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t150002_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,10,7,0,6,3] [] [] t150002 = true := by
  decide +kernel
def t150001 : CertTree := (.conflictDup 0 4 5 7)
theorem t150001_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,10,7,0,6,3] [] [] t150001 = true := by
  decide +kernel
def t150000 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150000_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,10,7,0,6,3] [11] [] t150000 = true := by
  decide +kernel
def t149999 : CertTree := (.branch false t181012 [(2,t181013),(4,t181014)])
theorem t149999_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,7,11,10,6,3] [] [] t149999 = true := by
  dsimp only [t149999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181012_ok,t181013_ok,t181014_ok]
  decide +kernel
def t149998 : CertTree := (.conflictDup 4 6 8 11)
theorem t149998_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,7,0,10,6,3] [] [] t149998 = true := by
  decide +kernel
def t149997 : CertTree := (.conflictDup 0 3 8 10)
theorem t149997_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,7,0,10,6,3] [] [] t149997 = true := by
  decide +kernel
def t149996 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149996_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,7,0,10,6,3] [11] [] t149996 = true := by
  decide +kernel
def t149995 : CertTree := (.conflictDup 6 8 8 10)
theorem t149995_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,7,10,11,6,3] [] [] t149995 = true := by
  decide +kernel
def t149994 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t149994_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,7,10,0,6,3] [] [] t149994 = true := by
  decide +kernel
def t149993 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t149993_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,7,10,0,6,3] [] [] t149993 = true := by
  decide +kernel
def t149992 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149992_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,7,10,0,6,3] [11] [] t149992 = true := by
  decide +kernel
def t149991 : CertTree := (.conflictDup 5 7 7 9)
theorem t149991_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,11,10,8,6,3] [] [] t149991 = true := by
  decide +kernel
def t149990 : CertTree := (.conflictDup 4 6 7 9)
theorem t149990_ok : checkTreeNode 12 85 12 [4,1,0,2,11,7,0,10,8,6,3] [] [] t149990 = true := by
  decide +kernel
def t149989 : CertTree := (.conflictDup 1 4 8 10)
theorem t149989_ok : checkTreeNode 12 85 12 [4,1,11,2,0,7,0,10,8,6,3] [] [] t149989 = true := by
  decide +kernel
def t149988 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149988_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,0,10,8,6,3] [11] [] t149988 = true := by
  decide +kernel
def t149987 : CertTree := (.conflictDup 6 8 8 11)
theorem t149987_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,11,8,10,6,3] [] [] t149987 = true := by
  decide +kernel
def t149986 : CertTree := (.conflictDup 4 6 7 9)
theorem t149986_ok : checkTreeNode 12 85 12 [4,1,0,2,11,7,0,8,10,6,3] [] [] t149986 = true := by
  decide +kernel
def t149985 : CertTree := (.conflictDup 0 3 8 10)
theorem t149985_ok : checkTreeNode 12 85 12 [4,1,11,2,0,7,0,8,10,6,3] [] [] t149985 = true := by
  decide +kernel
def t149984 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149984_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,0,8,10,6,3] [11] [] t149984 = true := by
  decide +kernel
def t149983 : CertTree := (.conflictDup 5 7 8 10)
theorem t149983_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,10,8,11,6,3] [] [] t149983 = true := by
  decide +kernel
def t149982 : CertTree := (.conflictDup 4 6 6 8)
theorem t149982_ok : checkTreeNode 12 85 12 [4,1,0,2,11,7,10,8,0,6,3] [] [] t149982 = true := by
  decide +kernel
def t149981 : CertTree := (.conflictDup 0 4 6 8)
theorem t149981_ok : checkTreeNode 12 85 12 [4,1,11,2,0,7,10,8,0,6,3] [] [] t149981 = true := by
  decide +kernel
def t149980 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149980_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,10,8,0,6,3] [11] [] t149980 = true := by
  decide +kernel
def t149979 : CertTree := (.conflictDup 6 8 8 11)
theorem t149979_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,8,11,10,6,3] [] [] t149979 = true := by
  decide +kernel
def t149978 : CertTree := (.branch false t181009 [(2,t181010),(7,t181011)])
theorem t149978_ok : checkTreeNode 12 85 12 [4,1,0,2,11,7,8,0,10,6,3] [] [] t149978 = true := by
  dsimp only [t149978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181009_ok,t181010_ok,t181011_ok]
  decide +kernel
def t149977 : CertTree := (.conflictDup 0 3 8 10)
theorem t149977_ok : checkTreeNode 12 85 12 [4,1,11,2,0,7,8,0,10,6,3] [] [] t149977 = true := by
  decide +kernel
def t149976 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149976_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,8,0,10,6,3] [11] [] t149976 = true := by
  decide +kernel
def t149975 : CertTree := (.branch false t181006 [(2,t181007),(4,t181008)])
theorem t149975_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,8,10,11,6,3] [] [] t149975 = true := by
  dsimp only [t149975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181006_ok,t181007_ok,t181008_ok]
  decide +kernel
def t149974 : CertTree := (.conflictDup 4 6 6 8)
theorem t149974_ok : checkTreeNode 12 85 12 [4,1,0,2,11,7,8,10,0,6,3] [] [] t149974 = true := by
  decide +kernel
def t149973 : CertTree := (.conflictDup 0 4 6 8)
theorem t149973_ok : checkTreeNode 12 85 12 [4,1,11,2,0,7,8,10,0,6,3] [] [] t149973 = true := by
  decide +kernel
def t149972 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149972_ok : checkTreeNode 12 85 12 [4,1,0,2,0,7,8,10,0,6,3] [11] [] t149972 = true := by
  decide +kernel
def t149971 : CertTree := (.conflictDup 5 7 7 9)
theorem t149971_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,9,11,6,7,3] [] [] t149971 = true := by
  decide +kernel
def t149970 : CertTree := (.conflictDup 3 5 8 10)
theorem t149970_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,9,0,6,7,3] [] [] t149970 = true := by
  decide +kernel
def t149969 : CertTree := (.conflictDup 0 3 8 11)
theorem t149969_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,9,0,6,7,3] [] [] t149969 = true := by
  decide +kernel
def t149968 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149968_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,9,0,6,7,3] [11] [] t149968 = true := by
  decide +kernel
def t149967 : CertTree := (.dual 8 [(1,p 0x1e39482c518820c2)] [])
theorem t149967_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,6,11,9,7,3] [] [] t149967 = true := by
  decide +kernel
def t149966 : CertTree := (.conflictDup 4 6 8 11)
theorem t149966_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,6,0,9,7,3] [] [] t149966 = true := by
  decide +kernel
def t149965 : CertTree := (.conflictDup 0 3 8 10)
theorem t149965_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,6,0,9,7,3] [] [] t149965 = true := by
  decide +kernel
def t149964 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149964_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,6,0,9,7,3] [11] [] t149964 = true := by
  decide +kernel
def t149963 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t149963_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,6,9,11,7,3] [] [] t149963 = true := by
  decide +kernel
def t149962 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t149962_ok : checkTreeNode 12 85 12 [4,1,0,2,11,8,6,9,0,7,3] [] [] t149962 = true := by
  decide +kernel
def t149961 : CertTree := (.conflictDup 1 4 5 7)
theorem t149961_ok : checkTreeNode 12 85 12 [4,1,11,2,0,8,6,9,0,7,3] [] [] t149961 = true := by
  decide +kernel
def t149960 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t149960_ok : checkTreeNode 12 85 12 [4,1,0,2,0,8,6,9,0,7,3] [11] [] t149960 = true := by
  decide +kernel
def t149959 : CertTree := (.conflictDup 5 7 7 9)
theorem t149959_ok : checkTreeNode 12 85 12 [4,1,0,2,0,6,11,9,8,7,3] [] [] t149959 = true := by
  decide +kernel
def t149958 : CertTree := (.conflictDup 4 6 7 9)
theorem t149958_ok : checkTreeNode 12 85 12 [4,1,0,2,11,6,0,9,8,7,3] [] [] t149958 = true := by
  decide +kernel
def t149957 : CertTree := (.conflictDup 0 4 8 11)
theorem t149957_ok : checkTreeNode 12 85 12 [4,1,11,2,0,6,0,9,8,7,3] [] [] t149957 = true := by
  decide +kernel
def t149956 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149956_ok : checkTreeNode 12 85 12 [4,1,0,2,0,6,0,9,8,7,3] [11] [] t149956 = true := by
  decide +kernel
def t149955 : CertTree := (.conflictDup 6 8 8 11)
theorem t149955_ok : checkTreeNode 12 85 12 [4,1,0,2,0,6,11,8,9,7,3] [] [] t149955 = true := by
  decide +kernel
def t149954 : CertTree := (.conflictDup 3 6 8 11)
theorem t149954_ok : checkTreeNode 12 85 12 [4,1,0,2,11,6,0,8,9,7,3] [] [] t149954 = true := by
  decide +kernel
def t149953 : CertTree := (.conflictDup 0 3 8 10)
theorem t149953_ok : checkTreeNode 12 85 12 [4,1,11,2,0,6,0,8,9,7,3] [] [] t149953 = true := by
  decide +kernel
def t149952 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t149952_ok : checkTreeNode 12 85 12 [4,1,0,2,0,6,0,8,9,7,3] [11] [] t149952 = true := by
  decide +kernel
def t149951 : CertTree := (.conflictDup 6 8 8 11)
theorem t149951_ok : checkTreeNode 12 85 12 [4,1,0,2,0,6,8,11,9,7,3] [] [] t149951 = true := by
  decide +kernel
def t149950 : CertTree := (.conflictDup 3 6 8 11)
theorem t149950_ok : checkTreeNode 12 85 12 [4,1,0,2,11,6,8,0,9,7,3] [] [] t149950 = true := by
  decide +kernel
def t149949 : CertTree := (.conflictDup 0 3 8 10)
theorem t149949_ok : checkTreeNode 12 85 12 [4,1,11,2,0,6,8,0,9,7,3] [] [] t149949 = true := by
  decide +kernel
def t149948 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t149948_ok : checkTreeNode 12 85 12 [4,1,0,2,0,6,8,0,9,7,3] [11] [] t149948 = true := by
  decide +kernel
def t110592 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x1ce7162948)] [])
theorem t110592_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,0,10,7,6,3] [] [] t110592 = true := by
  decide +kernel
def t110591 : CertTree := (.branch false t150008 [(2,t150009),(4,t150010),(7,t150011)])
theorem t110591_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,10,0,7,6,3] [] [] t110591 = true := by
  dsimp only [t110591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150008_ok,t150009_ok,t150010_ok,t150011_ok]
  decide +kernel
def t110590 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce),(1667,p 0x39ce)] [])
theorem t110590_ok : checkTreeNode 12 85 11 [4,1,0,2,10,8,0,0,7,6,3] [] [] t110590 = true := by
  decide +kernel
def t110589 : CertTree := (.conflictDup 1 4 8 10)
theorem t110589_ok : checkTreeNode 12 85 11 [4,1,10,2,0,8,0,0,7,6,3] [] [] t110589 = true := by
  decide +kernel
def t110588 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110588_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,0,0,7,6,3] [10] [] t110588 = true := by
  decide +kernel
def t110587 : CertTree := (.branch false t150004 [(2,t150005),(4,t150006),(6,t150007)])
theorem t110587_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,0,7,10,6,3] [] [] t110587 = true := by
  dsimp only [t110587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150004_ok,t150005_ok,t150006_ok,t150007_ok]
  decide +kernel
def t110586 : CertTree := (.branch false t150000 [(2,t150001),(4,t150002),(8,t150003)])
theorem t110586_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,10,7,0,6,3] [] [] t110586 = true := by
  dsimp only [t110586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150000_ok,t150001_ok,t150002_ok,t150003_ok]
  decide +kernel
def t110585 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730739439c82c518820c2),(1,p 0x94a439ce)] [])
theorem t110585_ok : checkTreeNode 12 85 11 [4,1,0,2,10,8,0,7,0,6,3] [] [] t110585 = true := by
  decide +kernel
def t110584 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t110584_ok : checkTreeNode 12 85 11 [4,1,10,2,0,8,0,7,0,6,3] [] [] t110584 = true := by
  decide +kernel
def t110583 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110583_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,0,7,0,6,3] [10] [] t110583 = true := by
  decide +kernel
def t110582 : CertTree := (.branch false t149996 [(2,t149997),(4,t149998),(7,t149999)])
theorem t110582_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,7,0,10,6,3] [] [] t110582 = true := by
  dsimp only [t110582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149996_ok,t149997_ok,t149998_ok,t149999_ok]
  decide +kernel
def t110581 : CertTree := (.branch false t149992 [(2,t149993),(4,t149994),(8,t149995)])
theorem t110581_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,7,10,0,6,3] [] [] t110581 = true := by
  dsimp only [t110581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149992_ok,t149993_ok,t149994_ok,t149995_ok]
  decide +kernel
def t110580 : CertTree := (.dual 8 [(1,p 0x175c941c420c2c518820c2),(1,p 0x264210)] [])
theorem t110580_ok : checkTreeNode 12 85 11 [4,1,0,2,10,8,7,0,0,6,3] [] [] t110580 = true := by
  decide +kernel
def t110579 : CertTree := (.conflictDup 0 3 5 7)
theorem t110579_ok : checkTreeNode 12 85 11 [4,1,10,2,0,8,7,0,0,6,3] [] [] t110579 = true := by
  decide +kernel
def t110578 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110578_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,7,0,0,6,3] [10] [] t110578 = true := by
  decide +kernel
def t110577 : CertTree := (.branch false t149988 [(2,t149989),(4,t149990),(6,t149991)])
theorem t110577_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,0,10,8,6,3] [] [] t110577 = true := by
  dsimp only [t110577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149988_ok,t149989_ok,t149990_ok,t149991_ok]
  decide +kernel
def t110576 : CertTree := (.conflictDup 5 7 8 11)
theorem t110576_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,10,0,8,6,3] [] [] t110576 = true := by
  decide +kernel
def t110575 : CertTree := (.conflictDup 4 6 8 11)
theorem t110575_ok : checkTreeNode 12 85 11 [4,1,0,2,10,7,0,0,8,6,3] [] [] t110575 = true := by
  decide +kernel
def t110574 : CertTree := (.conflictDup 0 4 8 11)
theorem t110574_ok : checkTreeNode 12 85 11 [4,1,10,2,0,7,0,0,8,6,3] [] [] t110574 = true := by
  decide +kernel
def t110573 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110573_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,0,0,8,6,3] [10] [] t110573 = true := by
  decide +kernel
def t110572 : CertTree := (.branch false t149984 [(2,t149985),(4,t149986),(6,t149987)])
theorem t110572_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,0,8,10,6,3] [] [] t110572 = true := by
  dsimp only [t110572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149984_ok,t149985_ok,t149986_ok,t149987_ok]
  decide +kernel
def t110571 : CertTree := (.branch false t149980 [(2,t149981),(4,t149982),(8,t149983)])
theorem t110571_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,10,8,0,6,3] [] [] t110571 = true := by
  dsimp only [t110571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149980_ok,t149981_ok,t149982_ok,t149983_ok]
  decide +kernel
def t110570 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730739439c82c518820c2),(1,p 0x94a439ce)] [])
theorem t110570_ok : checkTreeNode 12 85 11 [4,1,0,2,10,7,0,8,0,6,3] [] [] t110570 = true := by
  decide +kernel
def t110569 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t110569_ok : checkTreeNode 12 85 11 [4,1,10,2,0,7,0,8,0,6,3] [] [] t110569 = true := by
  decide +kernel
def t110568 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110568_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,0,8,0,6,3] [10] [] t110568 = true := by
  decide +kernel
def t110567 : CertTree := (.branch false t149976 [(2,t149977),(4,t149978),(7,t149979)])
theorem t110567_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,8,0,10,6,3] [] [] t110567 = true := by
  dsimp only [t110567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149976_ok,t149977_ok,t149978_ok,t149979_ok]
  decide +kernel
def t110566 : CertTree := (.branch false t149972 [(2,t149973),(4,t149974),(8,t149975)])
theorem t110566_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,8,10,0,6,3] [] [] t110566 = true := by
  dsimp only [t110566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149972_ok,t149973_ok,t149974_ok,t149975_ok]
  decide +kernel
def t110565 : CertTree := (.dual 8 [(1,p 0x175c941c420c2c518820c2),(1,p 0x264210)] [])
theorem t110565_ok : checkTreeNode 12 85 11 [4,1,0,2,10,7,8,0,0,6,3] [] [] t110565 = true := by
  decide +kernel
def t110564 : CertTree := (.conflictDup 0 3 5 7)
theorem t110564_ok : checkTreeNode 12 85 11 [4,1,10,2,0,7,8,0,0,6,3] [] [] t110564 = true := by
  decide +kernel
def t110563 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t110563_ok : checkTreeNode 12 85 11 [4,1,0,2,0,7,8,0,0,6,3] [10] [] t110563 = true := by
  decide +kernel
def t110562 : CertTree := (.branch false t149968 [(2,t149969),(4,t149970),(7,t149971)])
theorem t110562_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,9,0,6,7,3] [] [] t110562 = true := by
  dsimp only [t110562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149968_ok,t149969_ok,t149970_ok,t149971_ok]
  decide +kernel
def t110561 : CertTree := (.branch false t149964 [(2,t149965),(4,t149966),(7,t149967)])
theorem t110561_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,6,0,9,7,3] [] [] t110561 = true := by
  dsimp only [t110561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149964_ok,t149965_ok,t149966_ok,t149967_ok]
  decide +kernel
def t110560 : CertTree := (.branch false t149960 [(2,t149961),(4,t149962),(8,t149963)])
theorem t110560_ok : checkTreeNode 12 85 11 [4,1,0,2,0,8,6,9,0,7,3] [] [] t110560 = true := by
  dsimp only [t110560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149960_ok,t149961_ok,t149962_ok,t149963_ok]
  decide +kernel
def t110559 : CertTree := (.branch false t149956 [(2,t149957),(4,t149958),(6,t149959)])
theorem t110559_ok : checkTreeNode 12 85 11 [4,1,0,2,0,6,0,9,8,7,3] [] [] t110559 = true := by
  dsimp only [t110559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149956_ok,t149957_ok,t149958_ok,t149959_ok]
  decide +kernel
def t110558 : CertTree := (.branch false t149952 [(2,t149953),(4,t149954),(6,t149955)])
theorem t110558_ok : checkTreeNode 12 85 11 [4,1,0,2,0,6,0,8,9,7,3] [] [] t110558 = true := by
  dsimp only [t110558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149952_ok,t149953_ok,t149954_ok,t149955_ok]
  decide +kernel
def t110557 : CertTree := (.branch false t149948 [(2,t149949),(4,t149950),(7,t149951)])
theorem t110557_ok : checkTreeNode 12 85 11 [4,1,0,2,0,6,8,0,9,7,3] [] [] t110557 = true := by
  dsimp only [t110557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149948_ok,t149949_ok,t149950_ok,t149951_ok]
  decide +kernel
def t72502 : CertTree := (.branch false t110588 [(2,t110589),(4,t110590),(6,t110591),(7,t110592)])
theorem t72502_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,0,0,7,6,3] [] [] t72502 = true := by
  dsimp only [t72502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110588_ok,t110589_ok,t110590_ok,t110591_ok,t110592_ok]
  decide +kernel
def t72501 : CertTree := (.branch false t110583 [(2,t110584),(4,t110585),(6,t110586),(8,t110587)])
theorem t72501_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,0,7,0,6,3] [] [] t72501 = true := by
  dsimp only [t72501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110583_ok,t110584_ok,t110585_ok,t110586_ok,t110587_ok]
  decide +kernel
def t72500 : CertTree := (.branch false t110578 [(2,t110579),(4,t110580),(7,t110581),(8,t110582)])
theorem t72500_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,7,0,0,6,3] [] [] t72500 = true := by
  dsimp only [t72500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110578_ok,t110579_ok,t110580_ok,t110581_ok,t110582_ok]
  decide +kernel
def t72499 : CertTree := (.branch false t110573 [(2,t110574),(4,t110575),(6,t110576),(7,t110577)])
theorem t72499_ok : checkTreeNode 12 85 10 [4,1,0,2,0,7,0,0,8,6,3] [] [] t72499 = true := by
  dsimp only [t72499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110573_ok,t110574_ok,t110575_ok,t110576_ok,t110577_ok]
  decide +kernel
def t72498 : CertTree := (.branch false t110568 [(2,t110569),(4,t110570),(6,t110571),(8,t110572)])
theorem t72498_ok : checkTreeNode 12 85 10 [4,1,0,2,0,7,0,8,0,6,3] [] [] t72498 = true := by
  dsimp only [t72498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110568_ok,t110569_ok,t110570_ok,t110571_ok,t110572_ok]
  decide +kernel
def t72497 : CertTree := (.branch false t110563 [(2,t110564),(4,t110565),(7,t110566),(8,t110567)])
theorem t72497_ok : checkTreeNode 12 85 10 [4,1,0,2,0,7,8,0,0,6,3] [] [] t72497 = true := by
  dsimp only [t72497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110563_ok,t110564_ok,t110565_ok,t110566_ok,t110567_ok]
  decide +kernel
def t72496 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t72496_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,0,9,6,7,3] [] [] t72496 = true := by
  decide +kernel
def t72495 : CertTree := (.advance 9 11 t110562)
theorem t72495_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,9,0,6,7,3] [] [] t72495 = true := by
  dsimp only [t72495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110562_ok]
  decide +kernel
def t72494 : CertTree := (.dual 9 [(1,p 0x2ea90730739439c82c518828c2),(1,p 0x2239ce)] [])
theorem t72494_ok : checkTreeNode 12 85 10 [4,1,0,2,9,8,0,0,6,7,3] [] [] t72494 = true := by
  decide +kernel
def t72493 : CertTree := (.conflictDup 1 3 9 11)
theorem t72493_ok : checkTreeNode 12 85 10 [4,1,9,2,0,8,0,0,6,7,3] [] [] t72493 = true := by
  decide +kernel
def t72492 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72492_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,0,0,6,7,3] [9] [] t72492 = true := by
  decide +kernel
def t72491 : CertTree := (.advance 9 11 t110561)
theorem t72491_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,6,0,9,7,3] [] [] t72491 = true := by
  dsimp only [t72491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110561_ok]
  decide +kernel
def t72490 : CertTree := (.advance 9 11 t110560)
theorem t72490_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,6,9,0,7,3] [] [] t72490 = true := by
  dsimp only [t72490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110560_ok]
  decide +kernel
def t72489 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t72489_ok : checkTreeNode 12 85 10 [4,1,0,2,9,8,6,0,0,7,3] [] [] t72489 = true := by
  decide +kernel
def t72488 : CertTree := (.conflictDup 1 3 9 11)
theorem t72488_ok : checkTreeNode 12 85 10 [4,1,9,2,0,8,6,0,0,7,3] [] [] t72488 = true := by
  decide +kernel
def t72487 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t72487_ok : checkTreeNode 12 85 10 [4,1,0,2,0,8,6,0,0,7,3] [9] [] t72487 = true := by
  decide +kernel
def t72486 : CertTree := (.advance 9 11 t110559)
theorem t72486_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,0,9,8,7,3] [] [] t72486 = true := by
  dsimp only [t72486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110559_ok]
  decide +kernel
def t72485 : CertTree := (.conflictDup 5 7 8 10)
theorem t72485_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,9,0,8,7,3] [] [] t72485 = true := by
  decide +kernel
def t72484 : CertTree := (.conflictDup 4 6 8 10)
theorem t72484_ok : checkTreeNode 12 85 10 [4,1,0,2,9,6,0,0,8,7,3] [] [] t72484 = true := by
  decide +kernel
def t72483 : CertTree := (.conflictDup 1 3 9 11)
theorem t72483_ok : checkTreeNode 12 85 10 [4,1,9,2,0,6,0,0,8,7,3] [] [] t72483 = true := by
  decide +kernel
def t72482 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t72482_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,0,0,8,7,3] [9] [] t72482 = true := by
  decide +kernel
def t72481 : CertTree := (.advance 9 11 t110558)
theorem t72481_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,0,8,9,7,3] [] [] t72481 = true := by
  dsimp only [t72481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110558_ok]
  decide +kernel
def t72480 : CertTree := (.dual 9999 [(345,p 0x5cb4a05a4e292622414834618828c2),(689,p 0x2e5a5025271e394824418820c2),(345,p 0x1725281a314824418820c2)] [])
theorem t72480_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,9,8,0,7,3] [] [] t72480 = true := by
  decide +kernel
def t72479 : CertTree := (.dual 12 [(1,p 0x5cb4a0a94730839441c834618830c2)] [])
theorem t72479_ok : checkTreeNode 12 85 10 [4,1,0,2,9,6,0,8,0,7,3] [] [] t72479 = true := by
  decide +kernel
def t72478 : CertTree := (.conflictDup 1 3 9 11)
theorem t72478_ok : checkTreeNode 12 85 10 [4,1,9,2,0,6,0,8,0,7,3] [] [] t72478 = true := by
  decide +kernel
def t72477 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72477_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,0,8,0,7,3] [9] [] t72477 = true := by
  decide +kernel
def t72476 : CertTree := (.advance 9 11 t110557)
theorem t72476_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,8,0,9,7,3] [] [] t72476 = true := by
  dsimp only [t72476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110557_ok]
  decide +kernel
def t72475 : CertTree := (.dual 9999 [(345,p 0x5cb4a05a4e292622414834618828c2),(689,p 0x2e5a5025271e394824418820c2),(345,p 0x1725281a314824418820c2)] [])
theorem t72475_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,8,9,0,7,3] [] [] t72475 = true := by
  decide +kernel
def t72474 : CertTree := (.dual 15 [(1,p 0x5d72d0716830941442083c718838c2)] [])
theorem t72474_ok : checkTreeNode 12 85 10 [4,1,0,2,9,6,8,0,0,7,3] [] [] t72474 = true := by
  decide +kernel
def t72473 : CertTree := (.conflictDup 1 3 9 11)
theorem t72473_ok : checkTreeNode 12 85 10 [4,1,9,2,0,6,8,0,0,7,3] [] [] t72473 = true := by
  decide +kernel
def t72472 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t72472_ok : checkTreeNode 12 85 10 [4,1,0,2,0,6,8,0,0,7,3] [9] [] t72472 = true := by
  decide +kernel
def t39045 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t39045_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,0,8,7,6,3] [] [] t39045 = true := by
  decide +kernel
def t39044 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39044_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,8,0,7,6,3] [] [] t39044 = true := by
  decide +kernel
def t39043 : CertTree := (.advance 9 11 t72502)
theorem t39043_ok : checkTreeNode 12 85 9 [4,1,0,2,0,8,0,0,7,6,3] [] [] t39043 = true := by
  dsimp only [t39043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72502_ok]
  decide +kernel
def t39042 : CertTree := (.dual 8 [(1,p 0x5d544731439882c518820c2),(1,p 0x318c)] [])
theorem t39042_ok : checkTreeNode 12 85 9 [4,1,0,2,8,0,0,0,7,6,3] [] [] t39042 = true := by
  decide +kernel
def t39041 : CertTree := (.conflictDup 1 3 9 11)
theorem t39041_ok : checkTreeNode 12 85 9 [4,1,8,2,0,0,0,0,7,6,3] [] [] t39041 = true := by
  decide +kernel
def t39040 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t39040_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,0,0,7,6,3] [8] [] t39040 = true := by
  decide +kernel
def t39039 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t39039_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,0,7,8,6,3] [] [] t39039 = true := by
  decide +kernel
def t39038 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39038_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,8,7,0,6,3] [] [] t39038 = true := by
  decide +kernel
def t39037 : CertTree := (.advance 9 11 t72501)
theorem t39037_ok : checkTreeNode 12 85 9 [4,1,0,2,0,8,0,7,0,6,3] [] [] t39037 = true := by
  dsimp only [t39037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72501_ok]
  decide +kernel
def t39036 : CertTree := (.dual 10000 [(741,p 0xb9694154c831439882c518828c2),(370,p 0xb96941344831431882c518828c2),(741,p 0x94a4318c)] [])
theorem t39036_ok : checkTreeNode 12 85 9 [4,1,0,2,8,0,0,7,0,6,3] [] [] t39036 = true := by
  decide +kernel
def t39035 : CertTree := (.conflictDup 1 3 9 11)
theorem t39035_ok : checkTreeNode 12 85 9 [4,1,8,2,0,0,0,7,0,6,3] [] [] t39035 = true := by
  decide +kernel
def t39034 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39034_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,0,7,0,6,3] [8] [] t39034 = true := by
  decide +kernel
def t39033 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39033_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,7,0,8,6,3] [] [] t39033 = true := by
  decide +kernel
def t39032 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39032_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,7,8,0,6,3] [] [] t39032 = true := by
  decide +kernel
def t39031 : CertTree := (.advance 9 11 t72500)
theorem t39031_ok : checkTreeNode 12 85 9 [4,1,0,2,0,8,7,0,0,6,3] [] [] t39031 = true := by
  dsimp only [t39031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72500_ok]
  decide +kernel
def t39030 : CertTree := (.dual 8 [(1,p 0xbae520e44731439882c518820c2),(1,p 0x318c)] [])
theorem t39030_ok : checkTreeNode 12 85 9 [4,1,0,2,8,0,7,0,0,6,3] [] [] t39030 = true := by
  decide +kernel
def t39029 : CertTree := (.conflictDup 1 3 9 11)
theorem t39029_ok : checkTreeNode 12 85 9 [4,1,8,2,0,0,7,0,0,6,3] [] [] t39029 = true := by
  decide +kernel
def t39028 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t39028_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,7,0,0,6,3] [8] [] t39028 = true := by
  decide +kernel
def t39027 : CertTree := (.advance 9 11 t72499)
theorem t39027_ok : checkTreeNode 12 85 9 [4,1,0,2,0,7,0,0,8,6,3] [] [] t39027 = true := by
  dsimp only [t39027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72499_ok]
  decide +kernel
def t39026 : CertTree := (.advance 9 11 t72498)
theorem t39026_ok : checkTreeNode 12 85 9 [4,1,0,2,0,7,0,8,0,6,3] [] [] t39026 = true := by
  dsimp only [t39026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72498_ok]
  decide +kernel
def t39025 : CertTree := (.advance 9 11 t72497)
theorem t39025_ok : checkTreeNode 12 85 9 [4,1,0,2,0,7,8,0,0,6,3] [] [] t39025 = true := by
  dsimp only [t39025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72497_ok]
  decide +kernel
def t39024 : CertTree := (.dual 11 [(1,p 0xbaea90730839439c834618828c2),(1,p 0xaa239ce),(1,p 0x9a239ce)] [])
theorem t39024_ok : checkTreeNode 12 85 9 [4,1,0,2,8,7,0,0,0,6,3] [] [] t39024 = true := by
  decide +kernel
def t39023 : CertTree := (.conflictDup 1 3 9 11)
theorem t39023_ok : checkTreeNode 12 85 9 [4,1,8,2,0,7,0,0,0,6,3] [] [] t39023 = true := by
  decide +kernel
def t39022 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t39022_ok : checkTreeNode 12 85 9 [4,1,0,2,0,7,0,0,0,6,3] [8] [] t39022 = true := by
  decide +kernel
def t39021 : CertTree := (.dual 6 [(1,p 0x2689e314824418820c2)] [])
theorem t39021_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,0,8,6,7,3] [] [] t39021 = true := by
  decide +kernel
def t39020 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39020_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,8,0,6,7,3] [] [] t39020 = true := by
  decide +kernel
def t39019 : CertTree := (.branch false t72492 [(2,t72493),(4,t72494),(6,t72495),(7,t72496)])
theorem t39019_ok : checkTreeNode 12 85 9 [4,1,0,2,0,8,0,0,6,7,3] [] [] t39019 = true := by
  dsimp only [t39019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72492_ok,t72493_ok,t72494_ok,t72495_ok,t72496_ok]
  decide +kernel
def t39018 : CertTree := (.conflictDup 3 5 9 11)
theorem t39018_ok : checkTreeNode 12 85 9 [4,1,0,2,8,0,0,0,6,7,3] [] [] t39018 = true := by
  decide +kernel
def t39017 : CertTree := (.conflictDup 2 4 9 11)
theorem t39017_ok : checkTreeNode 12 85 9 [4,1,8,2,0,0,0,0,6,7,3] [] [] t39017 = true := by
  decide +kernel
def t39016 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t39016_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,0,0,6,7,3] [8] [] t39016 = true := by
  decide +kernel
def t39015 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39015_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,6,0,8,7,3] [] [] t39015 = true := by
  decide +kernel
def t39014 : CertTree := (.dual 8 [(1,p 0xb96940a49c89e39482c518820c2),(1,p 0x318c)] [])
theorem t39014_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,6,8,0,7,3] [] [] t39014 = true := by
  decide +kernel
def t39013 : CertTree := (.branch false t72487 [(2,t72488),(4,t72489),(7,t72490),(8,t72491)])
theorem t39013_ok : checkTreeNode 12 85 9 [4,1,0,2,0,8,6,0,0,7,3] [] [] t39013 = true := by
  dsimp only [t39013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72487_ok,t72488_ok,t72489_ok,t72490_ok,t72491_ok]
  decide +kernel
def t39012 : CertTree := (.conflictDup 3 5 9 11)
theorem t39012_ok : checkTreeNode 12 85 9 [4,1,0,2,8,0,6,0,0,7,3] [] [] t39012 = true := by
  decide +kernel
def t39011 : CertTree := (.conflictDup 2 4 9 11)
theorem t39011_ok : checkTreeNode 12 85 9 [4,1,8,2,0,0,6,0,0,7,3] [] [] t39011 = true := by
  decide +kernel
def t39010 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t39010_ok : checkTreeNode 12 85 9 [4,1,0,2,0,0,6,0,0,7,3] [8] [] t39010 = true := by
  decide +kernel
def t39009 : CertTree := (.branch false t72482 [(2,t72483),(4,t72484),(6,t72485),(7,t72486)])
theorem t39009_ok : checkTreeNode 12 85 9 [4,1,0,2,0,6,0,0,8,7,3] [] [] t39009 = true := by
  dsimp only [t39009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72482_ok,t72483_ok,t72484_ok,t72485_ok,t72486_ok]
  decide +kernel
def t39008 : CertTree := (.branch false t72477 [(2,t72478),(4,t72479),(6,t72480),(8,t72481)])
theorem t39008_ok : checkTreeNode 12 85 9 [4,1,0,2,0,6,0,8,0,7,3] [] [] t39008 = true := by
  dsimp only [t39008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72477_ok,t72478_ok,t72479_ok,t72480_ok,t72481_ok]
  decide +kernel
def t39007 : CertTree := (.branch false t72472 [(2,t72473),(4,t72474),(7,t72475),(8,t72476)])
theorem t39007_ok : checkTreeNode 12 85 9 [4,1,0,2,0,6,8,0,0,7,3] [] [] t39007 = true := by
  dsimp only [t39007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72472_ok,t72473_ok,t72474_ok,t72475_ok,t72476_ok]
  decide +kernel
def t39006 : CertTree := (.conflictDup 3 5 9 11)
theorem t39006_ok : checkTreeNode 12 85 9 [4,1,0,2,8,6,0,0,0,7,3] [] [] t39006 = true := by
  decide +kernel
def t39005 : CertTree := (.conflictDup 2 4 9 11)
theorem t39005_ok : checkTreeNode 12 85 9 [4,1,8,2,0,6,0,0,0,7,3] [] [] t39005 = true := by
  decide +kernel
def t39004 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t39004_ok : checkTreeNode 12 85 9 [4,1,0,2,0,6,0,0,0,7,3] [8] [] t39004 = true := by
  decide +kernel
def t19364 : CertTree := (.branch false t39040 [(2,t39041),(4,t39042),(5,t39043),(6,t39044),(7,t39045)])
theorem t19364_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,0,0,7,6,3] [] [] t19364 = true := by
  dsimp only [t19364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39040_ok,t39041_ok,t39042_ok,t39043_ok,t39044_ok,t39045_ok]
  decide +kernel
def t19363 : CertTree := (.branch false t39034 [(2,t39035),(4,t39036),(5,t39037),(6,t39038),(8,t39039)])
theorem t19363_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,0,7,0,6,3] [] [] t19363 = true := by
  dsimp only [t19363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39034_ok,t39035_ok,t39036_ok,t39037_ok,t39038_ok,t39039_ok]
  decide +kernel
def t19362 : CertTree := (.branch false t39028 [(2,t39029),(4,t39030),(5,t39031),(7,t39032),(8,t39033)])
theorem t19362_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,7,0,0,6,3] [] [] t19362 = true := by
  dsimp only [t19362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39028_ok,t39029_ok,t39030_ok,t39031_ok,t39032_ok,t39033_ok]
  decide +kernel
def t19361 : CertTree := (.branch false t39022 [(2,t39023),(4,t39024),(6,t39025),(7,t39026),(8,t39027)])
theorem t19361_ok : checkTreeNode 12 85 8 [4,1,0,2,0,7,0,0,0,6,3] [] [] t19361 = true := by
  dsimp only [t19361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39022_ok,t39023_ok,t39024_ok,t39025_ok,t39026_ok,t39027_ok]
  decide +kernel
def t19360 : CertTree := (.conflictDup 3 5 9 11)
theorem t19360_ok : checkTreeNode 12 85 8 [4,1,0,2,7,0,0,0,0,6,3] [] [] t19360 = true := by
  decide +kernel
def t19359 : CertTree := (.conflictDup 2 4 9 11)
theorem t19359_ok : checkTreeNode 12 85 8 [4,1,7,2,0,0,0,0,0,6,3] [] [] t19359 = true := by
  decide +kernel
def t19358 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19358_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,0,0,0,6,3] [7] [] t19358 = true := by
  decide +kernel
def t19357 : CertTree := (.branch false t39016 [(2,t39017),(4,t39018),(5,t39019),(6,t39020),(7,t39021)])
theorem t19357_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,0,0,6,7,3] [] [] t19357 = true := by
  dsimp only [t19357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39016_ok,t39017_ok,t39018_ok,t39019_ok,t39020_ok,t39021_ok]
  decide +kernel
def t19356 : CertTree := (.dual 10003 [(278,p 0x2e5a922d482e9a239482c518828c2),(278,p 0x2e5a922d482a9a239482c518828c2),(833,p 0x2e5a922d482689a314824418820c2),(833,p 0x294a1a294a)] [])
theorem t19356_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,0,7,6,0,3] [] [] t19356 = true := by
  decide +kernel
def t19355 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t19355_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,7,0,6,0,3] [] [] t19355 = true := by
  decide +kernel
def t19354 : CertTree := (.dual 10003 [(455,p 0x2e5a925d324e61e39482c518820c2),(454,p 0x2e5a925d320e61e39482c518820c2),(455,p 0x2e5a925d320e61e394824418820c2)] [])
theorem t19354_ok : checkTreeNode 12 85 8 [4,1,0,2,0,7,0,0,6,0,3] [] [] t19354 = true := by
  decide +kernel
def t19353 : CertTree := (.dual 10003 [(323,p 0x2e5a925d74c9314418834618830c2),(322,p 0x2e5a925d74c8314398834518828c2),(323,p 0x2e5a925d344731439882c518828c2)] [])
theorem t19353_ok : checkTreeNode 12 85 8 [4,1,0,2,7,0,0,0,6,0,3] [] [] t19353 = true := by
  decide +kernel
def t19352 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19352_ok : checkTreeNode 12 85 8 [4,1,7,2,0,0,0,0,6,0,3] [] [] t19352 = true := by
  decide +kernel
def t19351 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19351_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,0,0,6,0,3] [7] [] t19351 = true := by
  decide +kernel
def t19350 : CertTree := (.branch false t39010 [(2,t39011),(4,t39012),(5,t39013),(7,t39014),(8,t39015)])
theorem t19350_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,6,0,0,7,3] [] [] t19350 = true := by
  dsimp only [t19350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39010_ok,t39011_ok,t39012_ok,t39013_ok,t39014_ok,t39015_ok]
  decide +kernel
def t19349 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t19349_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,6,0,7,0,3] [] [] t19349 = true := by
  decide +kernel
def t19348 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t19348_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,6,7,0,0,3] [] [] t19348 = true := by
  decide +kernel
def t19347 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t19347_ok : checkTreeNode 12 85 8 [4,1,0,2,0,7,6,0,0,0,3] [] [] t19347 = true := by
  decide +kernel
def t19346 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t19346_ok : checkTreeNode 12 85 8 [4,1,0,2,7,0,6,0,0,0,3] [] [] t19346 = true := by
  decide +kernel
def t19345 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4d11ca40c51852882942),(1,p 0xbaeb9283913c62902946),(2,p 0x5d75c841c89e3148),(3,p 0x5d744841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t19345_ok : checkTreeNode 12 85 8 [4,1,7,2,0,0,6,0,0,0,3] [] [] t19345 = true := by
  decide +kernel
def t19344 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19344_ok : checkTreeNode 12 85 8 [4,1,0,2,0,0,6,0,0,0,3] [7] [] t19344 = true := by
  decide +kernel
def t19343 : CertTree := (.branch false t39004 [(2,t39005),(4,t39006),(6,t39007),(7,t39008),(8,t39009)])
theorem t19343_ok : checkTreeNode 12 85 8 [4,1,0,2,0,6,0,0,0,7,3] [] [] t19343 = true := by
  dsimp only [t19343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39004_ok,t39005_ok,t39006_ok,t39007_ok,t39008_ok,t39009_ok]
  decide +kernel
def t19342 : CertTree := (.dual 10003 [(455,p 0x2e5a925d324e61e39482c518820c2),(454,p 0x2e5a925d320e61e39482c518820c2),(455,p 0x2e5a925d320e61e394824418820c2)] [])
theorem t19342_ok : checkTreeNode 12 85 8 [4,1,0,2,0,6,0,0,7,0,3] [] [] t19342 = true := by
  decide +kernel
def t19341 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t19341_ok : checkTreeNode 12 85 8 [4,1,0,2,0,6,0,7,0,0,3] [] [] t19341 = true := by
  decide +kernel
def t19340 : CertTree := (.dual 10002 [(1111,p 0x2ebae4a0e21061e394824418820c2),(556,p 0x2eba6420e21061e394824418820c2)] [])
theorem t19340_ok : checkTreeNode 12 85 8 [4,1,0,2,0,6,7,0,0,0,3] [] [] t19340 = true := by
  decide +kernel
def t19339 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19339_ok : checkTreeNode 12 85 8 [4,1,0,2,7,6,0,0,0,0,3] [] [] t19339 = true := by
  decide +kernel
def t19338 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t19338_ok : checkTreeNode 12 85 8 [4,1,7,2,0,6,0,0,0,0,3] [] [] t19338 = true := by
  decide +kernel
def t19337 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t19337_ok : checkTreeNode 12 85 8 [4,1,0,2,0,6,0,0,0,0,3] [7] [] t19337 = true := by
  decide +kernel
def t8907 : CertTree := (.branch false t19358 [(2,t19359),(4,t19360),(5,t19361),(6,t19362),(7,t19363),(8,t19364)])
theorem t8907_ok : checkTreeNode 12 85 7 [4,1,0,2,0,0,0,0,0,6,3] [] [] t8907 = true := by
  dsimp only [t8907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19358_ok,t19359_ok,t19360_ok,t19361_ok,t19362_ok,t19363_ok,t19364_ok]
  decide +kernel
def t8906 : CertTree := (.branch false t19351 [(2,t19352),(4,t19353),(5,t19354),(6,t19355),(7,t19356),(9,t19357)])
theorem t8906_ok : checkTreeNode 12 85 7 [4,1,0,2,0,0,0,0,6,0,3] [] [] t8906 = true := by
  dsimp only [t8906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19351_ok,t19352_ok,t19353_ok,t19354_ok,t19355_ok,t19356_ok,t19357_ok]
  decide +kernel
def t8905 : CertTree := (.dual 10000 [(323,p 0x5d72d282e9a2414834618828c2),(322,p 0x5d72d282689e39482c518820c2),(645,p 0x5d72d282689e314824418820c2)] [])
theorem t8905_ok : checkTreeNode 12 85 7 [4,1,0,2,0,0,0,6,0,0,3] [] [] t8905 = true := by
  decide +kernel
def t8904 : CertTree := (.branch false t19344 [(2,t19345),(4,t19346),(5,t19347),(7,t19348),(8,t19349),(9,t19350)])
theorem t8904_ok : checkTreeNode 12 85 7 [4,1,0,2,0,0,6,0,0,0,3] [] [] t8904 = true := by
  dsimp only [t8904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19344_ok,t19345_ok,t19346_ok,t19347_ok,t19348_ok,t19349_ok,t19350_ok]
  decide +kernel
def t8903 : CertTree := (.branch false t19337 [(2,t19338),(4,t19339),(6,t19340),(7,t19341),(8,t19342),(9,t19343)])
theorem t8903_ok : checkTreeNode 12 85 7 [4,1,0,2,0,6,0,0,0,0,3] [] [] t8903 = true := by
  dsimp only [t8903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19337_ok,t19338_ok,t19339_ok,t19340_ok,t19341_ok,t19342_ok,t19343_ok]
  decide +kernel
def t8902 : CertTree := (.dual 40 [(1,p 0x5d75d74c8314418834618830c2),(1,p 0x5d75d74c8314398834518828c2),(2,p 0x5d75d344731439882c518828c2),(3,p 0xbaa89e318c)] [])
theorem t8902_ok : checkTreeNode 12 85 7 [4,1,0,2,6,0,0,0,0,0,3] [] [] t8902 = true := by
  decide +kernel
def t8901 : CertTree := (.dual 48 [(2,p 0x5d75d74d11ca40c51852882942),(1,p 0x175d74d13c62902946),(2,p 0xbaeba289e3148),(3,p 0xbae8a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t8901_ok : checkTreeNode 12 85 7 [4,1,6,2,0,0,0,0,0,0,3] [] [] t8901 = true := by
  decide +kernel
def t8900 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394834518828c2),(1,p 0xbaeba689e31482c418820c2),(2,p 0xbaeba289e314824418820c2),(3,p 0xbae8a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t8900_ok : checkTreeNode 12 85 7 [4,1,0,2,0,0,0,0,0,0,3] [6] [] t8900 = true := by
  decide +kernel
def t3317 : CertTree := (.branch false t8900 [(2,t8901),(4,t8902),(5,t8903),(6,t8904),(7,t8905),(8,t8906),(9,t8907)])
theorem t3317_ok : checkTreeNode 12 85 6 [4,1,0,2,0,0,0,0,0,0,3] [] [] t3317 = true := by
  dsimp only [t3317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8900_ok,t8901_ok,t8902_ok,t8903_ok,t8904_ok,t8905_ok,t8906_ok,t8907_ok]
  decide +kernel
def t945 : CertTree := (.dual 10000 [(606,p 0xbae5a505d344829068a310b),(303,p 0xbae5a504d13462905883109),(303,p 0xbae5a504513462904883109),(303,p 0x2d4a0c6305),(455,p 0x16a503)] [])
theorem t945_ok : checkTreeNode 12 85 5 [0,1,0,2,0,0,0,4,0,0,3] [] [] t945 = true := by
  decide +kernel
def t944 : CertTree := (.dual 10003 [(476,p 0xbaeb9683913c72905883109),(953,p 0xbaea9283913c72905883109),(1428,p 0x14a503)] [])
theorem t944_ok : checkTreeNode 12 85 5 [0,1,0,2,0,0,4,0,0,0,3] [] [] t944 = true := by
  decide +kernel
def t943 : CertTree := (.dual 10003 [(1429,p 0xbaeba641cc3c72905883109),(1428,p 0x14a503)] [])
theorem t943_ok : checkTreeNode 12 85 5 [0,1,0,2,0,4,0,0,0,0,3] [] [] t943 = true := by
  decide +kernel
def t942 : CertTree := (.dual 10003 [(81,p 0xbaebae990628731068c310d),(651,p 0xbaebae990628731068a310b),(81,p 0xbaeba688e628731068a310b),(163,p 0xbaeba688e62863105883109),(81,p 0xbaea9e78e62863105883109),(163,p 0x2e5a523cd18c50c6205),(4552,p 0x3)] [])
theorem t942_ok : checkTreeNode 12 85 5 [0,1,0,2,4,0,0,0,0,0,3] [] [] t942 = true := by
  decide +kernel
def t941 : CertTree := (.dual 48 [(2,p 0xbaebae9a2394818a30a510b),(1,p 0x5d75d344f18a40a5189),(2,p 0x2ebae8a278c5209),(3,p 0x2eba289e68a5207),(1,p 0xb52889e68a5285),(15,p 0x3)] [])
theorem t941_ok : checkTreeNode 12 85 5 [0,1,4,2,0,0,0,0,0,0,3] [] [] t941 = true := by
  decide +kernel
def t940 : CertTree := (.advance 0 2 t3317)
theorem t940_ok : checkTreeNode 12 85 5 [4,1,0,2,0,0,0,0,0,0,3] [] [] t940 = true := by
  dsimp only [t940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3317_ok]
  decide +kernel
end Pure12L85
