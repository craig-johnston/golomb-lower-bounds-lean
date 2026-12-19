import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207070 : CertTree := (.conflictDup 3 6 6 9)
theorem t207070_ok : checkTreeNode 12 85 15 [2,1,0,10,11,7,6,14,8,4,5] [] [] t207070 = true := by
  decide +kernel
def t207069 : CertTree := (.conflictDup 0 3 8 11)
theorem t207069_ok : checkTreeNode 12 85 15 [2,1,14,10,11,7,6,0,8,4,5] [] [] t207069 = true := by
  decide +kernel
def t207068 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207068_ok : checkTreeNode 12 85 15 [2,1,0,10,11,7,6,0,8,4,5] [14] [] t207068 = true := by
  decide +kernel
def t198705 : CertTree := (.conflictDup 4 6 7 9)
theorem t198705_ok : checkTreeNode 12 85 14 [2,1,0,10,12,8,6,13,7,4,5] [] [] t198705 = true := by
  decide +kernel
def t198704 : CertTree := (.conflictDup 0 3 8 11)
theorem t198704_ok : checkTreeNode 12 85 14 [2,1,13,10,12,8,6,0,7,4,5] [] [] t198704 = true := by
  decide +kernel
def t198703 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198703_ok : checkTreeNode 12 85 14 [2,1,0,10,12,8,6,0,7,4,5] [13] [] t198703 = true := by
  decide +kernel
def t198702 : CertTree := (.branch false t207068 [(2,t207069),(7,t207070)])
theorem t198702_ok : checkTreeNode 12 85 14 [2,1,0,10,11,7,6,0,8,4,5] [] [] t198702 = true := by
  dsimp only [t198702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207068_ok,t207069_ok,t207070_ok]
  decide +kernel
def t180043 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t180043_ok : checkTreeNode 12 85 13 [2,1,0,10,0,8,6,12,7,4,5] [] [] t180043 = true := by
  decide +kernel
def t180042 : CertTree := (.branch false t198703 [(2,t198704),(7,t198705)])
theorem t180042_ok : checkTreeNode 12 85 13 [2,1,0,10,12,8,6,0,7,4,5] [] [] t180042 = true := by
  dsimp only [t180042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198703_ok,t198704_ok,t198705_ok]
  decide +kernel
def t180041 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t180041_ok : checkTreeNode 12 85 13 [2,1,12,10,0,8,6,0,7,4,5] [] [] t180041 = true := by
  decide +kernel
def t180040 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180040_ok : checkTreeNode 12 85 13 [2,1,0,10,0,8,6,0,7,4,5] [12] [] t180040 = true := by
  decide +kernel
def t180039 : CertTree := (.conflictDup 3 5 6 8)
theorem t180039_ok : checkTreeNode 12 85 13 [2,1,0,10,8,0,6,12,7,4,5] [] [] t180039 = true := by
  decide +kernel
def t180038 : CertTree := (.conflictDup 3 5 5 7)
theorem t180038_ok : checkTreeNode 12 85 13 [2,1,0,10,8,12,6,0,7,4,5] [] [] t180038 = true := by
  decide +kernel
def t180037 : CertTree := (.dual 1 [(1,p 0x8420318c)] [])
theorem t180037_ok : checkTreeNode 12 85 13 [2,1,12,10,8,0,6,0,7,4,5] [] [] t180037 = true := by
  decide +kernel
def t180036 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180036_ok : checkTreeNode 12 85 13 [2,1,0,10,8,0,6,0,7,4,5] [12] [] t180036 = true := by
  decide +kernel
def t180035 : CertTree := (.conflictDup 3 5 6 8)
theorem t180035_ok : checkTreeNode 12 85 13 [2,1,0,8,10,0,6,12,7,4,5] [] [] t180035 = true := by
  decide +kernel
def t180034 : CertTree := (.conflictDup 3 5 5 7)
theorem t180034_ok : checkTreeNode 12 85 13 [2,1,0,8,10,12,6,0,7,4,5] [] [] t180034 = true := by
  decide +kernel
def t180033 : CertTree := (.dual 8 [(1,p 0x2e4a0e3c73143188),(1,p 0x1121071e318a)] [])
theorem t180033_ok : checkTreeNode 12 85 13 [2,1,12,8,10,0,6,0,7,4,5] [] [] t180033 = true := by
  decide +kernel
def t180032 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180032_ok : checkTreeNode 12 85 13 [2,1,0,8,10,0,6,0,7,4,5] [12] [] t180032 = true := by
  decide +kernel
def t180031 : CertTree := (.conflictDup 5 7 8 10)
theorem t180031_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,6,7,12,4,5] [] [] t180031 = true := by
  decide +kernel
def t180030 : CertTree := (.conflictDup 1 3 6 8)
theorem t180030_ok : checkTreeNode 12 85 13 [2,1,12,11,8,10,6,7,0,4,5] [] [] t180030 = true := by
  decide +kernel
def t180029 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180029_ok : checkTreeNode 12 85 13 [2,1,0,11,8,10,6,7,0,4,5] [12] [] t180029 = true := by
  decide +kernel
def t180028 : CertTree := (.conflictDup 4 6 7 9)
theorem t180028_ok : checkTreeNode 12 85 13 [2,1,0,10,8,11,6,7,12,4,5] [] [] t180028 = true := by
  decide +kernel
def t180027 : CertTree := (.conflictDup 1 3 6 8)
theorem t180027_ok : checkTreeNode 12 85 13 [2,1,12,10,8,11,6,7,0,4,5] [] [] t180027 = true := by
  decide +kernel
def t180026 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180026_ok : checkTreeNode 12 85 13 [2,1,0,10,8,11,6,7,0,4,5] [12] [] t180026 = true := by
  decide +kernel
def t180025 : CertTree := (.conflictDup 4 6 8 11)
theorem t180025_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,6,7,12,4,5] [] [] t180025 = true := by
  decide +kernel
def t180024 : CertTree := (.conflictDup 1 3 6 8)
theorem t180024_ok : checkTreeNode 12 85 13 [2,1,12,8,11,10,6,7,0,4,5] [] [] t180024 = true := by
  decide +kernel
def t180023 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180023_ok : checkTreeNode 12 85 13 [2,1,0,8,11,10,6,7,0,4,5] [12] [] t180023 = true := by
  decide +kernel
def t180022 : CertTree := (.conflictDup 4 6 8 11)
theorem t180022_ok : checkTreeNode 12 85 13 [2,1,0,8,10,11,6,7,12,4,5] [] [] t180022 = true := by
  decide +kernel
def t180021 : CertTree := (.conflictDup 1 3 6 8)
theorem t180021_ok : checkTreeNode 12 85 13 [2,1,12,8,10,11,6,7,0,4,5] [] [] t180021 = true := by
  decide +kernel
def t180020 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180020_ok : checkTreeNode 12 85 13 [2,1,0,8,10,11,6,7,0,4,5] [12] [] t180020 = true := by
  decide +kernel
def t180019 : CertTree := (.advance 5 7 t198702)
theorem t180019_ok : checkTreeNode 12 85 13 [2,1,0,10,11,7,6,0,8,4,5] [] [] t180019 = true := by
  dsimp only [t180019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198702_ok]
  decide +kernel
def t180018 : CertTree := (.conflictDup 4 7 8 11)
theorem t180018_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,6,10,12,4,5] [] [] t180018 = true := by
  decide +kernel
def t180017 : CertTree := (.conflictDup 2 4 5 8)
theorem t180017_ok : checkTreeNode 12 85 13 [2,1,12,11,8,7,6,10,0,4,5] [] [] t180017 = true := by
  decide +kernel
def t180016 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180016_ok : checkTreeNode 12 85 13 [2,1,0,11,8,7,6,10,0,4,5] [12] [] t180016 = true := by
  decide +kernel
def t180015 : CertTree := (.conflictDup 4 7 8 11)
theorem t180015_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,6,11,12,4,5] [] [] t180015 = true := by
  decide +kernel
def t180014 : CertTree := (.conflictDup 1 3 5 7)
theorem t180014_ok : checkTreeNode 12 85 13 [2,1,12,10,8,7,6,11,0,4,5] [] [] t180014 = true := by
  decide +kernel
def t180013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180013_ok : checkTreeNode 12 85 13 [2,1,0,10,8,7,6,11,0,4,5] [12] [] t180013 = true := by
  decide +kernel
def t180012 : CertTree := (.conflictDup 4 6 8 11)
theorem t180012_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,6,11,10,4,5] [] [] t180012 = true := by
  decide +kernel
def t180011 : CertTree := (.conflictDup 1 4 7 9)
theorem t180011_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,6,11,10,4,5] [] [] t180011 = true := by
  decide +kernel
def t180010 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180010_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,6,11,10,4,5] [12] [] t180010 = true := by
  decide +kernel
def t180009 : CertTree := (.conflictDup 3 5 8 11)
theorem t180009_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,6,10,11,4,5] [] [] t180009 = true := by
  decide +kernel
def t180008 : CertTree := (.conflictDup 2 4 8 11)
theorem t180008_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,6,10,11,4,5] [] [] t180008 = true := by
  decide +kernel
def t180007 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180007_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,6,10,11,4,5] [12] [] t180007 = true := by
  decide +kernel
def t180006 : CertTree := (.conflictDup 6 8 8 10)
theorem t180006_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,6,10,12,4,5] [] [] t180006 = true := by
  decide +kernel
def t180005 : CertTree := (.conflictDup 0 4 5 8)
theorem t180005_ok : checkTreeNode 12 85 13 [2,1,12,8,11,7,6,10,0,4,5] [] [] t180005 = true := by
  decide +kernel
def t180004 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180004_ok : checkTreeNode 12 85 13 [2,1,0,8,11,7,6,10,0,4,5] [12] [] t180004 = true := by
  decide +kernel
def t180003 : CertTree := (.conflictDup 4 7 7 9)
theorem t180003_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,6,12,11,4,5] [] [] t180003 = true := by
  decide +kernel
def t180002 : CertTree := (.conflictDup 2 4 8 11)
theorem t180002_ok : checkTreeNode 12 85 13 [2,1,12,8,10,7,6,0,11,4,5] [] [] t180002 = true := by
  decide +kernel
def t180001 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180001_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,6,0,11,4,5] [12] [] t180001 = true := by
  decide +kernel
def t180000 : CertTree := (.conflictDup 5 7 8 10)
theorem t180000_ok : checkTreeNode 12 85 13 [2,1,0,11,7,10,6,8,12,4,5] [] [] t180000 = true := by
  decide +kernel
def t179999 : CertTree := (.conflictDup 1 4 5 8)
theorem t179999_ok : checkTreeNode 12 85 13 [2,1,12,11,7,10,6,8,0,4,5] [] [] t179999 = true := by
  decide +kernel
def t179998 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179998_ok : checkTreeNode 12 85 13 [2,1,0,11,7,10,6,8,0,4,5] [12] [] t179998 = true := by
  decide +kernel
def t179997 : CertTree := (.conflictDup 4 7 8 11)
theorem t179997_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,6,10,12,4,5] [] [] t179997 = true := by
  decide +kernel
def t179996 : CertTree := (.conflictDup 1 4 5 8)
theorem t179996_ok : checkTreeNode 12 85 13 [2,1,12,11,7,8,6,10,0,4,5] [] [] t179996 = true := by
  decide +kernel
def t179995 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179995_ok : checkTreeNode 12 85 13 [2,1,0,11,7,8,6,10,0,4,5] [12] [] t179995 = true := by
  decide +kernel
def t179994 : CertTree := (.conflictDup 4 6 8 11)
theorem t179994_ok : checkTreeNode 12 85 13 [2,1,0,8,7,12,6,11,10,4,5] [] [] t179994 = true := by
  decide +kernel
def t179993 : CertTree := (.conflictDup 0 5 7 11)
theorem t179993_ok : checkTreeNode 12 85 13 [2,1,12,8,7,0,6,11,10,4,5] [] [] t179993 = true := by
  decide +kernel
def t179992 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179992_ok : checkTreeNode 12 85 13 [2,1,0,8,7,0,6,11,10,4,5] [12] [] t179992 = true := by
  decide +kernel
def t179991 : CertTree := (.conflictDup 3 6 7 10)
theorem t179991_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,6,12,10,4,5] [] [] t179991 = true := by
  decide +kernel
def t179990 : CertTree := (.conflictDup 0 3 3 5)
theorem t179990_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,6,0,10,4,5] [] [] t179990 = true := by
  decide +kernel
def t179989 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179989_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,6,0,10,4,5] [12] [] t179989 = true := by
  decide +kernel
def t179988 : CertTree := (.conflictDup 6 8 8 10)
theorem t179988_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,6,10,12,4,5] [] [] t179988 = true := by
  decide +kernel
def t179987 : CertTree := (.conflictDup 2 5 5 8)
theorem t179987_ok : checkTreeNode 12 85 13 [2,1,12,8,7,11,6,10,0,4,5] [] [] t179987 = true := by
  decide +kernel
def t179986 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t179986_ok : checkTreeNode 12 85 13 [2,1,0,8,7,11,6,10,0,4,5] [12] [] t179986 = true := by
  decide +kernel
def t148216 : CertTree := (.branch false t180040 [(2,t180041),(4,t180042),(7,t180043)])
theorem t148216_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,0,7,4,5] [] [] t148216 = true := by
  dsimp only [t148216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180040_ok,t180041_ok,t180042_ok,t180043_ok]
  decide +kernel
def t148215 : CertTree := (.branch false t180036 [(2,t180037),(5,t180038),(7,t180039)])
theorem t148215_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,0,7,4,5] [] [] t148215 = true := by
  dsimp only [t148215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180036_ok,t180037_ok,t180038_ok,t180039_ok]
  decide +kernel
def t148214 : CertTree := (.branch false t180032 [(2,t180033),(5,t180034),(7,t180035)])
theorem t148214_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,0,7,4,5] [] [] t148214 = true := by
  dsimp only [t148214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180032_ok,t180033_ok,t180034_ok,t180035_ok]
  decide +kernel
def t148213 : CertTree := (.conflictDup 4 6 7 9)
theorem t148213_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,6,7,11,4,5] [] [] t148213 = true := by
  decide +kernel
def t148212 : CertTree := (.conflictDup 3 5 5 8)
theorem t148212_ok : checkTreeNode 12 85 12 [2,1,0,11,10,8,6,7,0,4,5] [] [] t148212 = true := by
  decide +kernel
def t148211 : CertTree := (.conflictDup 0 3 5 7)
theorem t148211_ok : checkTreeNode 12 85 12 [2,1,11,0,10,8,6,7,0,4,5] [] [] t148211 = true := by
  decide +kernel
def t148210 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148210_ok : checkTreeNode 12 85 12 [2,1,0,0,10,8,6,7,0,4,5] [11] [] t148210 = true := by
  decide +kernel
def t148209 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t148209_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,7,11,4,5] [] [] t148209 = true := by
  decide +kernel
def t148208 : CertTree := (.conflictDup 3 5 5 8)
theorem t148208_ok : checkTreeNode 12 85 12 [2,1,0,10,11,8,6,7,0,4,5] [] [] t148208 = true := by
  decide +kernel
def t148207 : CertTree := (.conflictDup 2 4 5 8)
theorem t148207_ok : checkTreeNode 12 85 12 [2,1,11,10,0,8,6,7,0,4,5] [] [] t148207 = true := by
  decide +kernel
def t148206 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148206_ok : checkTreeNode 12 85 12 [2,1,0,10,0,8,6,7,0,4,5] [11] [] t148206 = true := by
  decide +kernel
def t148205 : CertTree := (.conflictDup 4 6 7 9)
theorem t148205_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,6,7,11,4,5] [] [] t148205 = true := by
  decide +kernel
def t148204 : CertTree := (.branch false t180029 [(2,t180030),(8,t180031)])
theorem t148204_ok : checkTreeNode 12 85 12 [2,1,0,11,8,10,6,7,0,4,5] [] [] t148204 = true := by
  dsimp only [t148204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180029_ok,t180030_ok,t180031_ok]
  decide +kernel
def t148203 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148203_ok : checkTreeNode 12 85 12 [2,1,11,0,8,10,6,7,0,4,5] [] [] t148203 = true := by
  decide +kernel
def t148202 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148202_ok : checkTreeNode 12 85 12 [2,1,0,0,8,10,6,7,0,4,5] [11] [] t148202 = true := by
  decide +kernel
def t148201 : CertTree := (.conflictDup 3 5 7 9)
theorem t148201_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,7,11,4,5] [] [] t148201 = true := by
  decide +kernel
def t148200 : CertTree := (.branch false t180026 [(2,t180027),(8,t180028)])
theorem t148200_ok : checkTreeNode 12 85 12 [2,1,0,10,8,11,6,7,0,4,5] [] [] t148200 = true := by
  dsimp only [t148200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180026_ok,t180027_ok,t180028_ok]
  decide +kernel
def t148199 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t148199_ok : checkTreeNode 12 85 12 [2,1,11,10,8,0,6,7,0,4,5] [] [] t148199 = true := by
  decide +kernel
def t148198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148198_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,6,7,0,4,5] [11] [] t148198 = true := by
  decide +kernel
def t148197 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t148197_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,6,7,11,4,5] [] [] t148197 = true := by
  decide +kernel
def t148196 : CertTree := (.branch false t180023 [(2,t180024),(8,t180025)])
theorem t148196_ok : checkTreeNode 12 85 12 [2,1,0,8,11,10,6,7,0,4,5] [] [] t148196 = true := by
  dsimp only [t148196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180023_ok,t180024_ok,t180025_ok]
  decide +kernel
def t148195 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t148195_ok : checkTreeNode 12 85 12 [2,1,11,8,0,10,6,7,0,4,5] [] [] t148195 = true := by
  decide +kernel
def t148194 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148194_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,6,7,0,4,5] [11] [] t148194 = true := by
  decide +kernel
def t148193 : CertTree := (.conflictDup 3 5 7 9)
theorem t148193_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,7,11,4,5] [] [] t148193 = true := by
  decide +kernel
def t148192 : CertTree := (.branch false t180020 [(2,t180021),(8,t180022)])
theorem t148192_ok : checkTreeNode 12 85 12 [2,1,0,8,10,11,6,7,0,4,5] [] [] t148192 = true := by
  dsimp only [t148192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180020_ok,t180021_ok,t180022_ok]
  decide +kernel
def t148191 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t148191_ok : checkTreeNode 12 85 12 [2,1,11,8,10,0,6,7,0,4,5] [] [] t148191 = true := by
  decide +kernel
def t148190 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148190_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,6,7,0,4,5] [11] [] t148190 = true := by
  decide +kernel
def t148189 : CertTree := (.conflictDup 6 8 8 11)
theorem t148189_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,6,11,8,4,5] [] [] t148189 = true := by
  decide +kernel
def t148188 : CertTree := (.advance 8 10 t180019)
theorem t148188_ok : checkTreeNode 12 85 12 [2,1,0,10,11,7,6,0,8,4,5] [] [] t148188 = true := by
  dsimp only [t148188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180019_ok]
  decide +kernel
def t148187 : CertTree := (.conflictDup 1 3 8 10)
theorem t148187_ok : checkTreeNode 12 85 12 [2,1,11,10,0,7,6,0,8,4,5] [] [] t148187 = true := by
  decide +kernel
def t148186 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148186_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,6,0,8,4,5] [11] [] t148186 = true := by
  decide +kernel
def t148185 : CertTree := (.conflictDup 4 7 7 10)
theorem t148185_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,6,8,11,4,5] [] [] t148185 = true := by
  decide +kernel
def t148184 : CertTree := (.conflictDup 3 5 5 8)
theorem t148184_ok : checkTreeNode 12 85 12 [2,1,0,11,10,7,6,8,0,4,5] [] [] t148184 = true := by
  decide +kernel
def t148183 : CertTree := (.conflictDup 0 3 6 8)
theorem t148183_ok : checkTreeNode 12 85 12 [2,1,11,0,10,7,6,8,0,4,5] [] [] t148183 = true := by
  decide +kernel
def t148182 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148182_ok : checkTreeNode 12 85 12 [2,1,0,0,10,7,6,8,0,4,5] [11] [] t148182 = true := by
  decide +kernel
def t148181 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t148181_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,6,8,11,4,5] [] [] t148181 = true := by
  decide +kernel
def t148180 : CertTree := (.conflictDup 3 5 5 8)
theorem t148180_ok : checkTreeNode 12 85 12 [2,1,0,10,11,7,6,8,0,4,5] [] [] t148180 = true := by
  decide +kernel
def t148179 : CertTree := (.conflictDup 0 3 6 8)
theorem t148179_ok : checkTreeNode 12 85 12 [2,1,11,10,0,7,6,8,0,4,5] [] [] t148179 = true := by
  decide +kernel
def t148178 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148178_ok : checkTreeNode 12 85 12 [2,1,0,10,0,7,6,8,0,4,5] [11] [] t148178 = true := by
  decide +kernel
def t148177 : CertTree := (.conflictDup 4 7 7 9)
theorem t148177_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,6,11,10,4,5] [] [] t148177 = true := by
  decide +kernel
def t148176 : CertTree := (.conflictDup 3 5 8 11)
theorem t148176_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,6,0,10,4,5] [] [] t148176 = true := by
  decide +kernel
def t148175 : CertTree := (.conflictDup 0 3 8 10)
theorem t148175_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,6,0,10,4,5] [] [] t148175 = true := by
  decide +kernel
def t148174 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t148174_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,6,0,10,4,5] [11] [] t148174 = true := by
  decide +kernel
def t148173 : CertTree := (.conflictDup 4 6 8 10)
theorem t148173_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,6,10,11,4,5] [] [] t148173 = true := by
  decide +kernel
def t148172 : CertTree := (.branch false t180016 [(2,t180017),(8,t180018)])
theorem t148172_ok : checkTreeNode 12 85 12 [2,1,0,11,8,7,6,10,0,4,5] [] [] t148172 = true := by
  dsimp only [t148172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180016_ok,t180017_ok,t180018_ok]
  decide +kernel
def t148171 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t148171_ok : checkTreeNode 12 85 12 [2,1,11,0,8,7,6,10,0,4,5] [] [] t148171 = true := by
  decide +kernel
def t148170 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148170_ok : checkTreeNode 12 85 12 [2,1,0,0,8,7,6,10,0,4,5] [11] [] t148170 = true := by
  decide +kernel
def t148169 : CertTree := (.conflictDup 4 6 8 10)
theorem t148169_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,6,0,11,4,5] [] [] t148169 = true := by
  decide +kernel
def t148168 : CertTree := (.branch false t180013 [(2,t180014),(8,t180015)])
theorem t148168_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,6,11,0,4,5] [] [] t148168 = true := by
  dsimp only [t148168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180013_ok,t180014_ok,t180015_ok]
  decide +kernel
def t148167 : CertTree := (.conflictDup 2 4 4 7)
theorem t148167_ok : checkTreeNode 12 85 12 [2,1,11,10,8,7,6,0,0,4,5] [] [] t148167 = true := by
  decide +kernel
def t148166 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148166_ok : checkTreeNode 12 85 12 [2,1,0,10,8,7,6,0,0,4,5] [11] [] t148166 = true := by
  decide +kernel
def t148165 : CertTree := (.branch false t180010 [(2,t180011),(4,t180012)])
theorem t148165_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,11,10,4,5] [] [] t148165 = true := by
  dsimp only [t148165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180010_ok,t180011_ok,t180012_ok]
  decide +kernel
def t148164 : CertTree := (.conflictDup 3 5 8 11)
theorem t148164_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,6,0,10,4,5] [] [] t148164 = true := by
  decide +kernel
def t148163 : CertTree := (.conflictDup 2 4 8 11)
theorem t148163_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,6,0,10,4,5] [] [] t148163 = true := by
  decide +kernel
def t148162 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t148162_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,0,10,4,5] [11] [] t148162 = true := by
  decide +kernel
def t148161 : CertTree := (.branch false t180007 [(2,t180008),(4,t180009)])
theorem t148161_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,10,11,4,5] [] [] t148161 = true := by
  dsimp only [t148161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180007_ok,t180008_ok,t180009_ok]
  decide +kernel
def t148160 : CertTree := (.branch false t180004 [(2,t180005),(8,t180006)])
theorem t148160_ok : checkTreeNode 12 85 12 [2,1,0,8,11,7,6,10,0,4,5] [] [] t148160 = true := by
  dsimp only [t148160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180004_ok,t180005_ok,t180006_ok]
  decide +kernel
def t148159 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t148159_ok : checkTreeNode 12 85 12 [2,1,11,8,0,7,6,10,0,4,5] [] [] t148159 = true := by
  decide +kernel
def t148158 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t148158_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,6,10,0,4,5] [11] [] t148158 = true := by
  decide +kernel
def t148157 : CertTree := (.branch false t180001 [(2,t180002),(7,t180003)])
theorem t148157_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,6,0,11,4,5] [] [] t148157 = true := by
  dsimp only [t148157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180001_ok,t180002_ok,t180003_ok]
  decide +kernel
def t148156 : CertTree := (.conflictDup 4 6 6 8)
theorem t148156_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,6,11,0,4,5] [] [] t148156 = true := by
  decide +kernel
def t148155 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t148155_ok : checkTreeNode 12 85 12 [2,1,11,8,10,7,6,0,0,4,5] [] [] t148155 = true := by
  decide +kernel
def t148154 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148154_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,6,0,0,4,5] [11] [] t148154 = true := by
  decide +kernel
def t148153 : CertTree := (.conflictDup 5 7 8 11)
theorem t148153_ok : checkTreeNode 12 85 12 [2,1,0,0,7,11,6,10,8,4,5] [] [] t148153 = true := by
  decide +kernel
def t148152 : CertTree := (.conflictDup 3 5 7 9)
theorem t148152_ok : checkTreeNode 12 85 12 [2,1,0,11,7,0,6,10,8,4,5] [] [] t148152 = true := by
  decide +kernel
def t148151 : CertTree := (.conflictDup 1 3 8 10)
theorem t148151_ok : checkTreeNode 12 85 12 [2,1,11,0,7,0,6,10,8,4,5] [] [] t148151 = true := by
  decide +kernel
def t148150 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148150_ok : checkTreeNode 12 85 12 [2,1,0,0,7,0,6,10,8,4,5] [11] [] t148150 = true := by
  decide +kernel
def t148149 : CertTree := (.conflictDup 4 7 7 10)
theorem t148149_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,6,8,11,4,5] [] [] t148149 = true := by
  decide +kernel
def t148148 : CertTree := (.branch false t179998 [(2,t179999),(8,t180000)])
theorem t148148_ok : checkTreeNode 12 85 12 [2,1,0,11,7,10,6,8,0,4,5] [] [] t148148 = true := by
  dsimp only [t148148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179998_ok,t179999_ok,t180000_ok]
  decide +kernel
def t148147 : CertTree := (.conflictDup 0 3 6 8)
theorem t148147_ok : checkTreeNode 12 85 12 [2,1,11,0,7,10,6,8,0,4,5] [] [] t148147 = true := by
  decide +kernel
def t148146 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148146_ok : checkTreeNode 12 85 12 [2,1,0,0,7,10,6,8,0,4,5] [11] [] t148146 = true := by
  decide +kernel
def t148145 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t148145_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,6,8,11,4,5] [] [] t148145 = true := by
  decide +kernel
def t148144 : CertTree := (.conflictDup 3 5 5 7)
theorem t148144_ok : checkTreeNode 12 85 12 [2,1,0,10,7,11,6,8,0,4,5] [] [] t148144 = true := by
  decide +kernel
def t148143 : CertTree := (.conflictDup 0 3 6 8)
theorem t148143_ok : checkTreeNode 12 85 12 [2,1,11,10,7,0,6,8,0,4,5] [] [] t148143 = true := by
  decide +kernel
def t148142 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148142_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,6,8,0,4,5] [11] [] t148142 = true := by
  decide +kernel
def t148141 : CertTree := (.conflictDup 4 6 8 10)
theorem t148141_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,6,10,11,4,5] [] [] t148141 = true := by
  decide +kernel
def t148140 : CertTree := (.branch false t179995 [(2,t179996),(8,t179997)])
theorem t148140_ok : checkTreeNode 12 85 12 [2,1,0,11,7,8,6,10,0,4,5] [] [] t148140 = true := by
  dsimp only [t148140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179995_ok,t179996_ok,t179997_ok]
  decide +kernel
def t148139 : CertTree := (.conflictDup 0 3 5 7)
theorem t148139_ok : checkTreeNode 12 85 12 [2,1,11,0,7,8,6,10,0,4,5] [] [] t148139 = true := by
  decide +kernel
def t148138 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t148138_ok : checkTreeNode 12 85 12 [2,1,0,0,7,8,6,10,0,4,5] [11] [] t148138 = true := by
  decide +kernel
def t148137 : CertTree := (.conflictDup 4 6 8 10)
theorem t148137_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,6,0,11,4,5] [] [] t148137 = true := by
  decide +kernel
def t148136 : CertTree := (.conflictDup 3 5 6 8)
theorem t148136_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,6,11,0,4,5] [] [] t148136 = true := by
  decide +kernel
def t148135 : CertTree := (.conflictDup 0 3 5 7)
theorem t148135_ok : checkTreeNode 12 85 12 [2,1,11,10,7,8,6,0,0,4,5] [] [] t148135 = true := by
  decide +kernel
def t148134 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148134_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,6,0,0,4,5] [11] [] t148134 = true := by
  decide +kernel
def t148133 : CertTree := (.branch false t179992 [(2,t179993),(5,t179994)])
theorem t148133_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,6,11,10,4,5] [] [] t148133 = true := by
  dsimp only [t148133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179992_ok,t179993_ok,t179994_ok]
  decide +kernel
def t148132 : CertTree := (.branch false t179989 [(2,t179990),(7,t179991)])
theorem t148132_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,6,0,10,4,5] [] [] t148132 = true := by
  dsimp only [t148132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179989_ok,t179990_ok,t179991_ok]
  decide +kernel
def t148131 : CertTree := (.conflictDup 2 4 8 11)
theorem t148131_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,6,0,10,4,5] [] [] t148131 = true := by
  decide +kernel
def t148130 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t148130_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,6,0,10,4,5] [11] [] t148130 = true := by
  decide +kernel
def t148129 : CertTree := (.conflictDup 3 5 8 10)
theorem t148129_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,6,10,11,4,5] [] [] t148129 = true := by
  decide +kernel
def t148128 : CertTree := (.branch false t179986 [(2,t179987),(8,t179988)])
theorem t148128_ok : checkTreeNode 12 85 12 [2,1,0,8,7,11,6,10,0,4,5] [] [] t148128 = true := by
  dsimp only [t148128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179986_ok,t179987_ok,t179988_ok]
  decide +kernel
def t148127 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t148127_ok : checkTreeNode 12 85 12 [2,1,11,8,7,0,6,10,0,4,5] [] [] t148127 = true := by
  decide +kernel
def t148126 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t148126_ok : checkTreeNode 12 85 12 [2,1,0,8,7,0,6,10,0,4,5] [11] [] t148126 = true := by
  decide +kernel
def t148125 : CertTree := (.conflictDup 3 5 8 10)
theorem t148125_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,0,11,4,5] [] [] t148125 = true := by
  decide +kernel
def t148124 : CertTree := (.conflictDup 4 6 6 8)
theorem t148124_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,11,0,4,5] [] [] t148124 = true := by
  decide +kernel
def t148123 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t148123_ok : checkTreeNode 12 85 12 [2,1,11,8,7,10,6,0,0,4,5] [] [] t148123 = true := by
  decide +kernel
def t148122 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t148122_ok : checkTreeNode 12 85 12 [2,1,0,8,7,10,6,0,0,4,5] [11] [] t148122 = true := by
  decide +kernel
def t108524 : CertTree := (.conflictDup 6 8 8 11)
theorem t108524_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,10,7,4,5] [] [] t108524 = true := by
  decide +kernel
def t108523 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t108523_ok : checkTreeNode 12 85 11 [2,1,0,0,10,8,6,0,7,4,5] [] [] t108523 = true := by
  decide +kernel
def t108522 : CertTree := (.advance 8 10 t148216)
theorem t108522_ok : checkTreeNode 12 85 11 [2,1,0,10,0,8,6,0,7,4,5] [] [] t108522 = true := by
  dsimp only [t108522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148216_ok]
  decide +kernel
def t108521 : CertTree := (.conflictDup 1 3 8 10)
theorem t108521_ok : checkTreeNode 12 85 11 [2,1,10,0,0,8,6,0,7,4,5] [] [] t108521 = true := by
  decide +kernel
def t108520 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t108520_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,0,7,4,5] [10] [] t108520 = true := by
  decide +kernel
def t108519 : CertTree := (.conflictDup 6 8 8 11)
theorem t108519_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,10,7,4,5] [] [] t108519 = true := by
  decide +kernel
def t108518 : CertTree := (.conflictDup 5 7 8 11)
theorem t108518_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,6,0,7,4,5] [] [] t108518 = true := by
  decide +kernel
def t108517 : CertTree := (.advance 8 10 t148215)
theorem t108517_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,6,0,7,4,5] [] [] t108517 = true := by
  dsimp only [t108517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148215_ok]
  decide +kernel
def t108516 : CertTree := (.conflictDup 1 3 8 10)
theorem t108516_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,6,0,7,4,5] [] [] t108516 = true := by
  decide +kernel
def t108515 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t108515_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,0,7,4,5] [10] [] t108515 = true := by
  decide +kernel
def t108514 : CertTree := (.conflictDup 6 8 8 11)
theorem t108514_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,10,7,4,5] [] [] t108514 = true := by
  decide +kernel
def t108513 : CertTree := (.conflictDup 5 7 8 11)
theorem t108513_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,6,0,7,4,5] [] [] t108513 = true := by
  decide +kernel
def t108512 : CertTree := (.advance 8 10 t148214)
theorem t108512_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,6,0,7,4,5] [] [] t108512 = true := by
  dsimp only [t108512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148214_ok]
  decide +kernel
def t108511 : CertTree := (.conflictDup 1 3 8 10)
theorem t108511_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,6,0,7,4,5] [] [] t108511 = true := by
  decide +kernel
def t108510 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t108510_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,0,7,4,5] [10] [] t108510 = true := by
  decide +kernel
def t108509 : CertTree := (.conflictDup 5 7 8 10)
theorem t108509_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,7,10,4,5] [] [] t108509 = true := by
  decide +kernel
def t108508 : CertTree := (.branch false t148210 [(2,t148211),(3,t148212),(8,t148213)])
theorem t108508_ok : checkTreeNode 12 85 11 [2,1,0,0,10,8,6,7,0,4,5] [] [] t108508 = true := by
  dsimp only [t108508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148210_ok,t148211_ok,t148212_ok,t148213_ok]
  decide +kernel
def t108507 : CertTree := (.branch false t148206 [(2,t148207),(4,t148208),(8,t148209)])
theorem t108507_ok : checkTreeNode 12 85 11 [2,1,0,10,0,8,6,7,0,4,5] [] [] t108507 = true := by
  dsimp only [t108507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148206_ok,t148207_ok,t148208_ok,t148209_ok]
  decide +kernel
def t108506 : CertTree := (.conflictDup 0 3 6 8)
theorem t108506_ok : checkTreeNode 12 85 11 [2,1,10,0,0,8,6,7,0,4,5] [] [] t108506 = true := by
  decide +kernel
def t108505 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t108505_ok : checkTreeNode 12 85 11 [2,1,0,0,0,8,6,7,0,4,5] [10] [] t108505 = true := by
  decide +kernel
def t108504 : CertTree := (.dual 10002 [(909,p 0x890628d2c518820c2),(455,p 0x890628d24418820c2),(454,p 0x318c)] [])
theorem t108504_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,7,10,4,5] [] [] t108504 = true := by
  decide +kernel
def t108503 : CertTree := (.branch false t148202 [(2,t148203),(3,t148204),(8,t148205)])
theorem t108503_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,6,7,0,4,5] [] [] t108503 = true := by
  dsimp only [t108503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148202_ok,t148203_ok,t148204_ok,t148205_ok]
  decide +kernel
def t108502 : CertTree := (.branch false t148198 [(2,t148199),(5,t148200),(8,t148201)])
theorem t108502_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,6,7,0,4,5] [] [] t108502 = true := by
  dsimp only [t108502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148198_ok,t148199_ok,t148200_ok,t148201_ok]
  decide +kernel
def t108501 : CertTree := (.conflictDup 0 3 6 8)
theorem t108501_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,6,7,0,4,5] [] [] t108501 = true := by
  decide +kernel
def t108500 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108500_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,6,7,0,4,5] [10] [] t108500 = true := by
  decide +kernel
def t108499 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t108499_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,7,10,4,5] [] [] t108499 = true := by
  decide +kernel
def t108498 : CertTree := (.branch false t148194 [(2,t148195),(4,t148196),(8,t148197)])
theorem t108498_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,6,7,0,4,5] [] [] t108498 = true := by
  dsimp only [t108498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148194_ok,t148195_ok,t148196_ok,t148197_ok]
  decide +kernel
def t108497 : CertTree := (.branch false t148190 [(2,t148191),(5,t148192),(8,t148193)])
theorem t108497_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,6,7,0,4,5] [] [] t108497 = true := by
  dsimp only [t108497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148190_ok,t148191_ok,t148192_ok,t148193_ok]
  decide +kernel
def t108496 : CertTree := (.conflictDup 0 3 6 8)
theorem t108496_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,6,7,0,4,5] [] [] t108496 = true := by
  decide +kernel
def t108495 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t108495_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,6,7,0,4,5] [10] [] t108495 = true := by
  decide +kernel
def t108494 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t108494_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,6,10,8,4,5] [] [] t108494 = true := by
  decide +kernel
def t108493 : CertTree := (.conflictDup 4 6 8 11)
theorem t108493_ok : checkTreeNode 12 85 11 [2,1,0,0,10,7,6,0,8,4,5] [] [] t108493 = true := by
  decide +kernel
def t108492 : CertTree := (.branch false t148186 [(2,t148187),(4,t148188),(7,t148189)])
theorem t108492_ok : checkTreeNode 12 85 11 [2,1,0,10,0,7,6,0,8,4,5] [] [] t108492 = true := by
  dsimp only [t108492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148186_ok,t148187_ok,t148188_ok,t148189_ok]
  decide +kernel
def t108491 : CertTree := (.conflictDup 0 3 5 7)
theorem t108491_ok : checkTreeNode 12 85 11 [2,1,10,0,0,7,6,0,8,4,5] [] [] t108491 = true := by
  decide +kernel
def t108490 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t108490_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,6,0,8,4,5] [10] [] t108490 = true := by
  decide +kernel
def t108489 : CertTree := (.conflictDup 6 8 8 10)
theorem t108489_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,6,8,10,4,5] [] [] t108489 = true := by
  decide +kernel
def t108488 : CertTree := (.branch false t148182 [(2,t148183),(3,t148184),(8,t148185)])
theorem t108488_ok : checkTreeNode 12 85 11 [2,1,0,0,10,7,6,8,0,4,5] [] [] t108488 = true := by
  dsimp only [t108488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148182_ok,t148183_ok,t148184_ok,t148185_ok]
  decide +kernel
def t108487 : CertTree := (.branch false t148178 [(2,t148179),(4,t148180),(8,t148181)])
theorem t108487_ok : checkTreeNode 12 85 11 [2,1,0,10,0,7,6,8,0,4,5] [] [] t108487 = true := by
  dsimp only [t108487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148178_ok,t148179_ok,t148180_ok,t148181_ok]
  decide +kernel
def t108486 : CertTree := (.conflictDup 0 3 5 7)
theorem t108486_ok : checkTreeNode 12 85 11 [2,1,10,0,0,7,6,8,0,4,5] [] [] t108486 = true := by
  decide +kernel
def t108485 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t108485_ok : checkTreeNode 12 85 11 [2,1,0,0,0,7,6,8,0,4,5] [10] [] t108485 = true := by
  decide +kernel
def t108484 : CertTree := (.branch false t148174 [(2,t148175),(3,t148176),(7,t148177)])
theorem t108484_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,6,0,10,4,5] [] [] t108484 = true := by
  dsimp only [t108484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148174_ok,t148175_ok,t148176_ok,t148177_ok]
  decide +kernel
def t108483 : CertTree := (.branch false t148170 [(2,t148171),(3,t148172),(8,t148173)])
theorem t108483_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,6,10,0,4,5] [] [] t108483 = true := by
  dsimp only [t108483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148170_ok,t148171_ok,t148172_ok,t148173_ok]
  decide +kernel
def t108482 : CertTree := (.branch false t148166 [(2,t148167),(7,t148168),(8,t148169)])
theorem t108482_ok : checkTreeNode 12 85 11 [2,1,0,10,8,7,6,0,0,4,5] [] [] t108482 = true := by
  dsimp only [t108482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148166_ok,t148167_ok,t148168_ok,t148169_ok]
  decide +kernel
def t108481 : CertTree := (.conflictDup 0 3 5 7)
theorem t108481_ok : checkTreeNode 12 85 11 [2,1,10,0,8,7,6,0,0,4,5] [] [] t108481 = true := by
  decide +kernel
def t108480 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108480_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,6,0,0,4,5] [10] [] t108480 = true := by
  decide +kernel
def t108479 : CertTree := (.branch false t148162 [(2,t148163),(4,t148164),(7,t148165)])
theorem t108479_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,6,0,10,4,5] [] [] t108479 = true := by
  dsimp only [t108479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148162_ok,t148163_ok,t148164_ok,t148165_ok]
  decide +kernel
def t108478 : CertTree := (.branch false t148158 [(2,t148159),(4,t148160),(8,t148161)])
theorem t108478_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,6,10,0,4,5] [] [] t108478 = true := by
  dsimp only [t108478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148158_ok,t148159_ok,t148160_ok,t148161_ok]
  decide +kernel
def t108477 : CertTree := (.branch false t148154 [(2,t148155),(7,t148156),(8,t148157)])
theorem t108477_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,6,0,0,4,5] [] [] t108477 = true := by
  dsimp only [t108477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148154_ok,t148155_ok,t148156_ok,t148157_ok]
  decide +kernel
def t108476 : CertTree := (.conflictDup 0 3 5 7)
theorem t108476_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,6,0,0,4,5] [] [] t108476 = true := by
  decide +kernel
def t108475 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108475_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,6,0,0,4,5] [10] [] t108475 = true := by
  decide +kernel
def t108474 : CertTree := (.branch false t148150 [(2,t148151),(3,t148152),(5,t148153)])
theorem t108474_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,10,8,4,5] [] [] t108474 = true := by
  dsimp only [t108474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148150_ok,t148151_ok,t148152_ok,t148153_ok]
  decide +kernel
def t108473 : CertTree := (.conflictDup 4 6 8 11)
theorem t108473_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,6,0,8,4,5] [] [] t108473 = true := by
  decide +kernel
def t108472 : CertTree := (.conflictDup 3 5 8 11)
theorem t108472_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,6,0,8,4,5] [] [] t108472 = true := by
  decide +kernel
def t108471 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t108471_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,6,0,8,4,5] [] [] t108471 = true := by
  decide +kernel
def t108470 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t108470_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,0,8,4,5] [10] [] t108470 = true := by
  decide +kernel
def t108469 : CertTree := (.conflictDup 6 8 8 10)
theorem t108469_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,8,10,4,5] [] [] t108469 = true := by
  decide +kernel
def t108468 : CertTree := (.branch false t148146 [(2,t148147),(3,t148148),(8,t148149)])
theorem t108468_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,6,8,0,4,5] [] [] t108468 = true := by
  dsimp only [t108468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148146_ok,t148147_ok,t148148_ok,t148149_ok]
  decide +kernel
def t108467 : CertTree := (.branch false t148142 [(2,t148143),(5,t148144),(8,t148145)])
theorem t108467_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,6,8,0,4,5] [] [] t108467 = true := by
  dsimp only [t108467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148142_ok,t148143_ok,t148144_ok,t148145_ok]
  decide +kernel
def t108466 : CertTree := (.dual 2 [(1,p 0x1494863182108),(1,p 0x63182108)] [])
theorem t108466_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,6,8,0,4,5] [] [] t108466 = true := by
  decide +kernel
def t108465 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t108465_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,6,8,0,4,5] [10] [] t108465 = true := by
  decide +kernel
def t108464 : CertTree := (.conflictDup 5 7 8 10)
theorem t108464_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,6,0,10,4,5] [] [] t108464 = true := by
  decide +kernel
def t108463 : CertTree := (.branch false t148138 [(2,t148139),(3,t148140),(8,t148141)])
theorem t108463_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,6,10,0,4,5] [] [] t108463 = true := by
  dsimp only [t108463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148138_ok,t148139_ok,t148140_ok,t148141_ok]
  decide +kernel
def t108462 : CertTree := (.branch false t148134 [(2,t148135),(7,t148136),(8,t148137)])
theorem t108462_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,6,0,0,4,5] [] [] t108462 = true := by
  dsimp only [t108462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148134_ok,t148135_ok,t148136_ok,t148137_ok]
  decide +kernel
def t108461 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t108461_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,6,0,0,4,5] [] [] t108461 = true := by
  decide +kernel
def t108460 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t108460_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,6,0,0,4,5] [10] [] t108460 = true := by
  decide +kernel
def t108459 : CertTree := (.branch false t148130 [(2,t148131),(5,t148132),(7,t148133)])
theorem t108459_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,0,10,4,5] [] [] t108459 = true := by
  dsimp only [t108459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148130_ok,t148131_ok,t148132_ok,t148133_ok]
  decide +kernel
def t108458 : CertTree := (.branch false t148126 [(2,t148127),(5,t148128),(8,t148129)])
theorem t108458_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,10,0,4,5] [] [] t108458 = true := by
  dsimp only [t108458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148126_ok,t148127_ok,t148128_ok,t148129_ok]
  decide +kernel
def t108457 : CertTree := (.branch false t148122 [(2,t148123),(7,t148124),(8,t148125)])
theorem t108457_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,6,0,0,4,5] [] [] t108457 = true := by
  dsimp only [t108457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148122_ok,t148123_ok,t148124_ok,t148125_ok]
  decide +kernel
def t108456 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t108456_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,6,0,0,4,5] [] [] t108456 = true := by
  decide +kernel
def t108455 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108455_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,6,0,0,4,5] [10] [] t108455 = true := by
  decide +kernel
def t70508 : CertTree := (.branch false t108520 [(2,t108521),(3,t108522),(4,t108523),(7,t108524)])
theorem t70508_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,0,7,4,5] [] [] t70508 = true := by
  dsimp only [t70508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108520_ok,t108521_ok,t108522_ok,t108523_ok,t108524_ok]
  decide +kernel
def t70507 : CertTree := (.branch false t108515 [(2,t108516),(3,t108517),(5,t108518),(7,t108519)])
theorem t70507_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,0,7,4,5] [] [] t70507 = true := by
  dsimp only [t70507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108515_ok,t108516_ok,t108517_ok,t108518_ok,t108519_ok]
  decide +kernel
def t70506 : CertTree := (.branch false t108510 [(2,t108511),(4,t108512),(5,t108513),(7,t108514)])
theorem t70506_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,0,7,4,5] [] [] t70506 = true := by
  dsimp only [t70506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108510_ok,t108511_ok,t108512_ok,t108513_ok,t108514_ok]
  decide +kernel
def t70505 : CertTree := (.branch false t108505 [(2,t108506),(3,t108507),(4,t108508),(8,t108509)])
theorem t70505_ok : checkTreeNode 12 85 10 [2,1,0,0,0,8,6,7,0,4,5] [] [] t70505 = true := by
  dsimp only [t70505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108505_ok,t108506_ok,t108507_ok,t108508_ok,t108509_ok]
  decide +kernel
def t70504 : CertTree := (.branch false t108500 [(2,t108501),(3,t108502),(5,t108503),(8,t108504)])
theorem t70504_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,6,7,0,4,5] [] [] t70504 = true := by
  dsimp only [t70504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108500_ok,t108501_ok,t108502_ok,t108503_ok,t108504_ok]
  decide +kernel
def t70503 : CertTree := (.branch false t108495 [(2,t108496),(4,t108497),(5,t108498),(8,t108499)])
theorem t70503_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,6,7,0,4,5] [] [] t70503 = true := by
  dsimp only [t70503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108495_ok,t108496_ok,t108497_ok,t108498_ok,t108499_ok]
  decide +kernel
def t70502 : CertTree := (.branch false t108490 [(2,t108491),(3,t108492),(4,t108493),(7,t108494)])
theorem t70502_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,6,0,8,4,5] [] [] t70502 = true := by
  dsimp only [t70502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108490_ok,t108491_ok,t108492_ok,t108493_ok,t108494_ok]
  decide +kernel
def t70501 : CertTree := (.branch false t108485 [(2,t108486),(3,t108487),(4,t108488),(8,t108489)])
theorem t70501_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,6,8,0,4,5] [] [] t70501 = true := by
  dsimp only [t70501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108485_ok,t108486_ok,t108487_ok,t108488_ok,t108489_ok]
  decide +kernel
def t70500 : CertTree := (.branch false t108480 [(2,t108481),(3,t108482),(7,t108483),(8,t108484)])
theorem t70500_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,6,0,0,4,5] [] [] t70500 = true := by
  dsimp only [t70500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108480_ok,t108481_ok,t108482_ok,t108483_ok,t108484_ok]
  decide +kernel
def t70499 : CertTree := (.branch false t108475 [(2,t108476),(4,t108477),(7,t108478),(8,t108479)])
theorem t70499_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,6,0,0,4,5] [] [] t70499 = true := by
  dsimp only [t70499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108475_ok,t108476_ok,t108477_ok,t108478_ok,t108479_ok]
  decide +kernel
def t70498 : CertTree := (.branch false t108470 [(2,t108471),(3,t108472),(5,t108473),(7,t108474)])
theorem t70498_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,0,8,4,5] [] [] t70498 = true := by
  dsimp only [t70498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108470_ok,t108471_ok,t108472_ok,t108473_ok,t108474_ok]
  decide +kernel
def t70497 : CertTree := (.branch false t108465 [(2,t108466),(3,t108467),(5,t108468),(8,t108469)])
theorem t70497_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,6,8,0,4,5] [] [] t70497 = true := by
  dsimp only [t70497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108465_ok,t108466_ok,t108467_ok,t108468_ok,t108469_ok]
  decide +kernel
def t70496 : CertTree := (.branch false t108460 [(2,t108461),(3,t108462),(7,t108463),(8,t108464)])
theorem t70496_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,6,0,0,4,5] [] [] t70496 = true := by
  dsimp only [t70496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108460_ok,t108461_ok,t108462_ok,t108463_ok,t108464_ok]
  decide +kernel
def t70495 : CertTree := (.branch false t108455 [(2,t108456),(5,t108457),(7,t108458),(8,t108459)])
theorem t70495_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,6,0,0,4,5] [] [] t70495 = true := by
  dsimp only [t70495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108455_ok,t108456_ok,t108457_ok,t108458_ok,t108459_ok]
  decide +kernel
def t37881 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t37881_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,8,7,4,5] [] [] t37881 = true := by
  decide +kernel
def t37880 : CertTree := (.advance 9 11 t70508)
theorem t37880_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,6,0,7,4,5] [] [] t37880 = true := by
  dsimp only [t37880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70508_ok]
  decide +kernel
def t37879 : CertTree := (.advance 9 11 t70507)
theorem t37879_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,6,0,7,4,5] [] [] t37879 = true := by
  dsimp only [t37879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70507_ok]
  decide +kernel
def t37878 : CertTree := (.advance 9 11 t70506)
theorem t37878_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,6,0,7,4,5] [] [] t37878 = true := by
  dsimp only [t37878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70506_ok]
  decide +kernel
def t37877 : CertTree := (.conflictDup 1 3 9 11)
theorem t37877_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,6,0,7,4,5] [] [] t37877 = true := by
  decide +kernel
def t37876 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37876_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,0,7,4,5] [8] [] t37876 = true := by
  decide +kernel
def t37875 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t37875_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,7,8,4,5] [] [] t37875 = true := by
  decide +kernel
def t37874 : CertTree := (.advance 9 11 t70505)
theorem t37874_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,6,7,0,4,5] [] [] t37874 = true := by
  dsimp only [t37874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70505_ok]
  decide +kernel
def t37873 : CertTree := (.advance 9 11 t70504)
theorem t37873_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,6,7,0,4,5] [] [] t37873 = true := by
  dsimp only [t37873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70504_ok]
  decide +kernel
def t37872 : CertTree := (.advance 9 11 t70503)
theorem t37872_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,6,7,0,4,5] [] [] t37872 = true := by
  dsimp only [t37872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70503_ok]
  decide +kernel
def t37871 : CertTree := (.conflictDup 1 3 9 11)
theorem t37871_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,6,7,0,4,5] [] [] t37871 = true := by
  decide +kernel
def t37870 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t37870_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,6,7,0,4,5] [8] [] t37870 = true := by
  decide +kernel
def t37869 : CertTree := (.advance 9 11 t70502)
theorem t37869_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,8,4,5] [] [] t37869 = true := by
  dsimp only [t37869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70502_ok]
  decide +kernel
def t37868 : CertTree := (.advance 9 11 t70501)
theorem t37868_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,8,0,4,5] [] [] t37868 = true := by
  dsimp only [t37868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70501_ok]
  decide +kernel
def t37867 : CertTree := (.advance 9 11 t70500)
theorem t37867_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,6,0,0,4,5] [] [] t37867 = true := by
  dsimp only [t37867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70500_ok]
  decide +kernel
def t37866 : CertTree := (.advance 9 11 t70499)
theorem t37866_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,6,0,0,4,5] [] [] t37866 = true := by
  dsimp only [t37866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70499_ok]
  decide +kernel
def t37865 : CertTree := (.conflictDup 1 3 9 11)
theorem t37865_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,6,0,0,4,5] [] [] t37865 = true := by
  decide +kernel
def t37864 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t37864_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,6,0,0,4,5] [8] [] t37864 = true := by
  decide +kernel
def t37863 : CertTree := (.advance 9 11 t70498)
theorem t37863_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,8,4,5] [] [] t37863 = true := by
  dsimp only [t37863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70498_ok]
  decide +kernel
def t37862 : CertTree := (.advance 9 11 t70497)
theorem t37862_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,8,0,4,5] [] [] t37862 = true := by
  dsimp only [t37862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70497_ok]
  decide +kernel
def t37861 : CertTree := (.advance 9 11 t70496)
theorem t37861_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,6,0,0,4,5] [] [] t37861 = true := by
  dsimp only [t37861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70496_ok]
  decide +kernel
def t37860 : CertTree := (.advance 9 11 t70495)
theorem t37860_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,6,0,0,4,5] [] [] t37860 = true := by
  dsimp only [t37860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70495_ok]
  decide +kernel
def t37859 : CertTree := (.conflictDup 1 3 9 11)
theorem t37859_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,6,0,0,4,5] [] [] t37859 = true := by
  decide +kernel
def t37858 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37858_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,6,0,0,4,5] [8] [] t37858 = true := by
  decide +kernel
def t19079 : CertTree := (.conflictDup 0 3 9 11)
theorem t19079_ok : checkTreeNode 12 85 8 [2,1,7,5,0,0,0,0,0,6,4] [] [] t19079 = true := by
  decide +kernel
def t19078 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t19078_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,0,0,6,4] [7] [] t19078 = true := by
  decide +kernel
def t19028 : CertTree := (.branch false t37876 [(2,t37877),(3,t37878),(4,t37879),(5,t37880),(7,t37881)])
theorem t19028_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,0,7,4,5] [] [] t19028 = true := by
  dsimp only [t19028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37876_ok,t37877_ok,t37878_ok,t37879_ok,t37880_ok,t37881_ok]
  decide +kernel
def t19027 : CertTree := (.branch false t37870 [(2,t37871),(3,t37872),(4,t37873),(5,t37874),(8,t37875)])
theorem t19027_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,6,7,0,4,5] [] [] t19027 = true := by
  dsimp only [t19027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37870_ok,t37871_ok,t37872_ok,t37873_ok,t37874_ok,t37875_ok]
  decide +kernel
def t19026 : CertTree := (.branch false t37864 [(2,t37865),(3,t37866),(4,t37867),(7,t37868),(8,t37869)])
theorem t19026_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,6,0,0,4,5] [] [] t19026 = true := by
  dsimp only [t19026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37864_ok,t37865_ok,t37866_ok,t37867_ok,t37868_ok,t37869_ok]
  decide +kernel
def t19025 : CertTree := (.branch false t37858 [(2,t37859),(3,t37860),(5,t37861),(7,t37862),(8,t37863)])
theorem t19025_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,6,0,0,4,5] [] [] t19025 = true := by
  dsimp only [t19025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37858_ok,t37859_ok,t37860_ok,t37861_ok,t37862_ok,t37863_ok]
  decide +kernel
end Pure12L85
