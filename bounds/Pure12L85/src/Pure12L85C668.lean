import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207117 : CertTree := (.conflictDup 1 3 8 11)
theorem t207117_ok : checkTreeNode 12 85 15 [2,1,14,7,10,12,8,13,6,5,4] [] [] t207117 = true := by
  decide +kernel
def t207116 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207116_ok : checkTreeNode 12 85 15 [2,1,0,7,10,12,8,13,6,5,4] [14] [] t207116 = true := by
  decide +kernel
def t199076 : CertTree := (.conflictDup 5 7 7 9)
theorem t199076_ok : checkTreeNode 12 85 14 [2,1,0,10,8,12,7,13,6,5,4] [] [] t199076 = true := by
  decide +kernel
def t199075 : CertTree := (.dual 10000 [(3333,p 0x22420e),(3334,p 0x4210)] [])
theorem t199075_ok : checkTreeNode 12 85 14 [2,1,13,10,8,12,7,0,6,5,4] [] [] t199075 = true := by
  decide +kernel
def t199074 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199074_ok : checkTreeNode 12 85 14 [2,1,0,10,8,12,7,0,6,5,4] [13] [] t199074 = true := by
  decide +kernel
def t199073 : CertTree := (.conflictDup 3 5 6 8)
theorem t199073_ok : checkTreeNode 12 85 14 [2,1,0,8,12,10,7,13,6,5,4] [] [] t199073 = true := by
  decide +kernel
def t199072 : CertTree := (.conflictDup 1 4 4 6)
theorem t199072_ok : checkTreeNode 12 85 14 [2,1,13,8,12,10,7,0,6,5,4] [] [] t199072 = true := by
  decide +kernel
def t199071 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199071_ok : checkTreeNode 12 85 14 [2,1,0,8,12,10,7,0,6,5,4] [13] [] t199071 = true := by
  decide +kernel
def t199070 : CertTree := (.conflictDup 5 7 7 9)
theorem t199070_ok : checkTreeNode 12 85 14 [2,1,0,8,10,12,7,13,6,5,4] [] [] t199070 = true := by
  decide +kernel
def t199069 : CertTree := (.conflictDup 1 4 4 6)
theorem t199069_ok : checkTreeNode 12 85 14 [2,1,13,8,10,12,7,0,6,5,4] [] [] t199069 = true := by
  decide +kernel
def t199068 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199068_ok : checkTreeNode 12 85 14 [2,1,0,8,10,12,7,0,6,5,4] [13] [] t199068 = true := by
  decide +kernel
def t199067 : CertTree := (.conflictDup 3 6 6 9)
theorem t199067_ok : checkTreeNode 12 85 14 [2,1,0,8,13,7,10,12,6,5,4] [] [] t199067 = true := by
  decide +kernel
def t199066 : CertTree := (.conflictDup 1 4 6 8)
theorem t199066_ok : checkTreeNode 12 85 14 [2,1,13,8,0,7,10,12,6,5,4] [] [] t199066 = true := by
  decide +kernel
def t199065 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199065_ok : checkTreeNode 12 85 14 [2,1,0,8,0,7,10,12,6,5,4] [13] [] t199065 = true := by
  decide +kernel
def t199064 : CertTree := (.conflictDup 4 6 7 9)
theorem t199064_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,10,13,6,5,4] [] [] t199064 = true := by
  decide +kernel
def t199063 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t199063_ok : checkTreeNode 12 85 14 [2,1,13,8,12,7,10,0,6,5,4] [] [] t199063 = true := by
  decide +kernel
def t199062 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199062_ok : checkTreeNode 12 85 14 [2,1,0,8,12,7,10,0,6,5,4] [13] [] t199062 = true := by
  decide +kernel
def t199061 : CertTree := (.conflictDup 5 7 7 9)
theorem t199061_ok : checkTreeNode 12 85 14 [2,1,0,8,10,7,12,13,6,5,4] [] [] t199061 = true := by
  decide +kernel
def t199060 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t199060_ok : checkTreeNode 12 85 14 [2,1,13,8,10,7,12,0,6,5,4] [] [] t199060 = true := by
  decide +kernel
def t199059 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199059_ok : checkTreeNode 12 85 14 [2,1,0,8,10,7,12,0,6,5,4] [13] [] t199059 = true := by
  decide +kernel
def t199058 : CertTree := (.conflictDup 4 6 6 8)
theorem t199058_ok : checkTreeNode 12 85 14 [2,1,0,10,7,13,8,12,6,5,4] [] [] t199058 = true := by
  decide +kernel
def t199057 : CertTree := (.conflictDup 2 4 7 10)
theorem t199057_ok : checkTreeNode 12 85 14 [2,1,13,10,7,0,8,12,6,5,4] [] [] t199057 = true := by
  decide +kernel
def t199056 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199056_ok : checkTreeNode 12 85 14 [2,1,0,10,7,0,8,12,6,5,4] [13] [] t199056 = true := by
  decide +kernel
def t199055 : CertTree := (.conflictDup 4 6 7 9)
theorem t199055_ok : checkTreeNode 12 85 14 [2,1,0,10,7,12,8,13,6,5,4] [] [] t199055 = true := by
  decide +kernel
def t199054 : CertTree := (.dual 2 [(1,p 0x4a10)] [])
theorem t199054_ok : checkTreeNode 12 85 14 [2,1,13,10,7,12,8,0,6,5,4] [] [] t199054 = true := by
  decide +kernel
def t199053 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199053_ok : checkTreeNode 12 85 14 [2,1,0,10,7,12,8,0,6,5,4] [13] [] t199053 = true := by
  decide +kernel
def t199052 : CertTree := (.conflictDup 3 5 7 9)
theorem t199052_ok : checkTreeNode 12 85 14 [2,1,0,7,12,10,8,13,6,5,4] [] [] t199052 = true := by
  decide +kernel
def t199051 : CertTree := (.dual 3 [(1,p 0x26420e)] [])
theorem t199051_ok : checkTreeNode 12 85 14 [2,1,13,7,12,10,8,0,6,5,4] [] [] t199051 = true := by
  decide +kernel
def t199050 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199050_ok : checkTreeNode 12 85 14 [2,1,0,7,12,10,8,0,6,5,4] [13] [] t199050 = true := by
  decide +kernel
def t199049 : CertTree := (.conflictDup 4 6 7 10)
theorem t199049_ok : checkTreeNode 12 85 14 [2,1,0,7,10,13,8,12,6,5,4] [] [] t199049 = true := by
  decide +kernel
def t199048 : CertTree := (.conflictDup 0 4 7 10)
theorem t199048_ok : checkTreeNode 12 85 14 [2,1,13,7,10,0,8,12,6,5,4] [] [] t199048 = true := by
  decide +kernel
def t199047 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199047_ok : checkTreeNode 12 85 14 [2,1,0,7,10,0,8,12,6,5,4] [13] [] t199047 = true := by
  decide +kernel
def t199046 : CertTree := (.branch false t207116 [(2,t207117)])
theorem t199046_ok : checkTreeNode 12 85 14 [2,1,0,7,10,12,8,13,6,5,4] [] [] t199046 = true := by
  dsimp only [t199046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207116_ok,t207117_ok]
  decide +kernel
def t199045 : CertTree := (.conflictDup 2 4 5 7)
theorem t199045_ok : checkTreeNode 12 85 14 [2,1,13,7,10,12,8,0,6,5,4] [] [] t199045 = true := by
  decide +kernel
def t199044 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199044_ok : checkTreeNode 12 85 14 [2,1,0,7,10,12,8,0,6,5,4] [13] [] t199044 = true := by
  decide +kernel
def t199043 : CertTree := (.conflictDup 3 5 7 9)
theorem t199043_ok : checkTreeNode 12 85 14 [2,1,0,7,12,8,10,13,6,5,4] [] [] t199043 = true := by
  decide +kernel
def t199042 : CertTree := (.conflictDup 2 4 4 6)
theorem t199042_ok : checkTreeNode 12 85 14 [2,1,13,7,12,8,10,0,6,5,4] [] [] t199042 = true := by
  decide +kernel
def t199041 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199041_ok : checkTreeNode 12 85 14 [2,1,0,7,12,8,10,0,6,5,4] [13] [] t199041 = true := by
  decide +kernel
def t199040 : CertTree := (.conflictDup 3 6 6 8)
theorem t199040_ok : checkTreeNode 12 85 14 [2,1,0,7,10,8,12,13,6,5,4] [] [] t199040 = true := by
  decide +kernel
def t199039 : CertTree := (.conflictDup 2 4 5 7)
theorem t199039_ok : checkTreeNode 12 85 14 [2,1,13,7,10,8,12,0,6,5,4] [] [] t199039 = true := by
  decide +kernel
def t199038 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199038_ok : checkTreeNode 12 85 14 [2,1,0,7,10,8,12,0,6,5,4] [13] [] t199038 = true := by
  decide +kernel
def t181026 : CertTree := (.conflictDup 6 8 8 11)
theorem t181026_ok : checkTreeNode 12 85 13 [4,1,0,0,2,6,12,9,11,7,3] [] [] t181026 = true := by
  decide +kernel
def t181025 : CertTree := (.conflictDup 3 6 7 9)
theorem t181025_ok : checkTreeNode 12 85 13 [4,1,0,12,2,6,0,9,11,7,3] [] [] t181025 = true := by
  decide +kernel
def t181024 : CertTree := (.dual 9998 [(833,p 0x990730839478c41862082902),(3334,p 0x39ce)] [])
theorem t181024_ok : checkTreeNode 12 85 13 [4,1,12,0,2,6,0,9,11,7,3] [] [] t181024 = true := by
  decide +kernel
def t181023 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181023_ok : checkTreeNode 12 85 13 [4,1,0,0,2,6,0,9,11,7,3] [12] [] t181023 = true := by
  decide +kernel
def t181005 : CertTree := (.conflictDup 3 5 7 9)
theorem t181005_ok : checkTreeNode 12 85 13 [2,1,0,10,8,0,7,12,6,5,4] [] [] t181005 = true := by
  decide +kernel
def t181004 : CertTree := (.branch false t199074 [(2,t199075),(7,t199076)])
theorem t181004_ok : checkTreeNode 12 85 13 [2,1,0,10,8,12,7,0,6,5,4] [] [] t181004 = true := by
  dsimp only [t181004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199074_ok,t199075_ok,t199076_ok]
  decide +kernel
def t181003 : CertTree := (.conflictDup 0 3 8 11)
theorem t181003_ok : checkTreeNode 12 85 13 [2,1,12,10,8,0,7,0,6,5,4] [] [] t181003 = true := by
  decide +kernel
def t181002 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181002_ok : checkTreeNode 12 85 13 [2,1,0,10,8,0,7,0,6,5,4] [12] [] t181002 = true := by
  decide +kernel
def t181001 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t181001_ok : checkTreeNode 12 85 13 [2,1,0,8,0,10,7,12,6,5,4] [] [] t181001 = true := by
  decide +kernel
def t181000 : CertTree := (.branch false t199071 [(2,t199072),(7,t199073)])
theorem t181000_ok : checkTreeNode 12 85 13 [2,1,0,8,12,10,7,0,6,5,4] [] [] t181000 = true := by
  dsimp only [t181000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199071_ok,t199072_ok,t199073_ok]
  decide +kernel
def t180999 : CertTree := (.conflictDup 0 3 8 11)
theorem t180999_ok : checkTreeNode 12 85 13 [2,1,12,8,0,10,7,0,6,5,4] [] [] t180999 = true := by
  decide +kernel
def t180998 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180998_ok : checkTreeNode 12 85 13 [2,1,0,8,0,10,7,0,6,5,4] [12] [] t180998 = true := by
  decide +kernel
def t180997 : CertTree := (.conflictDup 3 5 7 9)
theorem t180997_ok : checkTreeNode 12 85 13 [2,1,0,8,10,0,7,12,6,5,4] [] [] t180997 = true := by
  decide +kernel
def t180996 : CertTree := (.branch false t199068 [(2,t199069),(7,t199070)])
theorem t180996_ok : checkTreeNode 12 85 13 [2,1,0,8,10,12,7,0,6,5,4] [] [] t180996 = true := by
  dsimp only [t180996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199068_ok,t199069_ok,t199070_ok]
  decide +kernel
def t180995 : CertTree := (.conflictDup 0 3 8 11)
theorem t180995_ok : checkTreeNode 12 85 13 [2,1,12,8,10,0,7,0,6,5,4] [] [] t180995 = true := by
  decide +kernel
def t180994 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180994_ok : checkTreeNode 12 85 13 [2,1,0,8,10,0,7,0,6,5,4] [12] [] t180994 = true := by
  decide +kernel
def t180993 : CertTree := (.branch false t199065 [(2,t199066),(4,t199067)])
theorem t180993_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,10,12,6,5,4] [] [] t180993 = true := by
  dsimp only [t180993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199065_ok,t199066_ok,t199067_ok]
  decide +kernel
def t180992 : CertTree := (.branch false t199062 [(2,t199063),(7,t199064)])
theorem t180992_ok : checkTreeNode 12 85 13 [2,1,0,8,12,7,10,0,6,5,4] [] [] t180992 = true := by
  dsimp only [t180992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199062_ok,t199063_ok,t199064_ok]
  decide +kernel
def t180991 : CertTree := (.conflictDup 0 3 8 11)
theorem t180991_ok : checkTreeNode 12 85 13 [2,1,12,8,0,7,10,0,6,5,4] [] [] t180991 = true := by
  decide +kernel
def t180990 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180990_ok : checkTreeNode 12 85 13 [2,1,0,8,0,7,10,0,6,5,4] [12] [] t180990 = true := by
  decide +kernel
def t180989 : CertTree := (.conflictDup 3 5 7 9)
theorem t180989_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,0,12,6,5,4] [] [] t180989 = true := by
  decide +kernel
def t180988 : CertTree := (.branch false t199059 [(2,t199060),(7,t199061)])
theorem t180988_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,12,0,6,5,4] [] [] t180988 = true := by
  dsimp only [t180988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199059_ok,t199060_ok,t199061_ok]
  decide +kernel
def t180987 : CertTree := (.conflictDup 0 3 8 11)
theorem t180987_ok : checkTreeNode 12 85 13 [2,1,12,8,10,7,0,0,6,5,4] [] [] t180987 = true := by
  decide +kernel
def t180986 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t180986_ok : checkTreeNode 12 85 13 [2,1,0,8,10,7,0,0,6,5,4] [12] [] t180986 = true := by
  decide +kernel
def t180985 : CertTree := (.branch false t199056 [(2,t199057),(5,t199058)])
theorem t180985_ok : checkTreeNode 12 85 13 [2,1,0,10,7,0,8,12,6,5,4] [] [] t180985 = true := by
  dsimp only [t180985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199056_ok,t199057_ok,t199058_ok]
  decide +kernel
def t180984 : CertTree := (.branch false t199053 [(2,t199054),(7,t199055)])
theorem t180984_ok : checkTreeNode 12 85 13 [2,1,0,10,7,12,8,0,6,5,4] [] [] t180984 = true := by
  dsimp only [t180984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199053_ok,t199054_ok,t199055_ok]
  decide +kernel
def t180983 : CertTree := (.conflictDup 0 3 8 11)
theorem t180983_ok : checkTreeNode 12 85 13 [2,1,12,10,7,0,8,0,6,5,4] [] [] t180983 = true := by
  decide +kernel
def t180982 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180982_ok : checkTreeNode 12 85 13 [2,1,0,10,7,0,8,0,6,5,4] [12] [] t180982 = true := by
  decide +kernel
def t180981 : CertTree := (.conflictDup 5 7 7 9)
theorem t180981_ok : checkTreeNode 12 85 13 [2,1,0,7,0,10,8,12,6,5,4] [] [] t180981 = true := by
  decide +kernel
def t180980 : CertTree := (.branch false t199050 [(2,t199051),(7,t199052)])
theorem t180980_ok : checkTreeNode 12 85 13 [2,1,0,7,12,10,8,0,6,5,4] [] [] t180980 = true := by
  dsimp only [t180980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199050_ok,t199051_ok,t199052_ok]
  decide +kernel
def t180979 : CertTree := (.conflictDup 0 3 8 11)
theorem t180979_ok : checkTreeNode 12 85 13 [2,1,12,7,0,10,8,0,6,5,4] [] [] t180979 = true := by
  decide +kernel
def t180978 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180978_ok : checkTreeNode 12 85 13 [2,1,0,7,0,10,8,0,6,5,4] [12] [] t180978 = true := by
  decide +kernel
def t180977 : CertTree := (.branch false t199047 [(2,t199048),(5,t199049)])
theorem t180977_ok : checkTreeNode 12 85 13 [2,1,0,7,10,0,8,12,6,5,4] [] [] t180977 = true := by
  dsimp only [t180977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199047_ok,t199048_ok,t199049_ok]
  decide +kernel
def t180976 : CertTree := (.branch false t199044 [(2,t199045),(7,t199046)])
theorem t180976_ok : checkTreeNode 12 85 13 [2,1,0,7,10,12,8,0,6,5,4] [] [] t180976 = true := by
  dsimp only [t180976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199044_ok,t199045_ok,t199046_ok]
  decide +kernel
def t180975 : CertTree := (.conflictDup 0 3 8 11)
theorem t180975_ok : checkTreeNode 12 85 13 [2,1,12,7,10,0,8,0,6,5,4] [] [] t180975 = true := by
  decide +kernel
def t180974 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t180974_ok : checkTreeNode 12 85 13 [2,1,0,7,10,0,8,0,6,5,4] [12] [] t180974 = true := by
  decide +kernel
def t180973 : CertTree := (.conflictDup 5 7 7 9)
theorem t180973_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,10,12,6,5,4] [] [] t180973 = true := by
  decide +kernel
def t180972 : CertTree := (.branch false t199041 [(2,t199042),(7,t199043)])
theorem t180972_ok : checkTreeNode 12 85 13 [2,1,0,7,12,8,10,0,6,5,4] [] [] t180972 = true := by
  dsimp only [t180972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199041_ok,t199042_ok,t199043_ok]
  decide +kernel
def t180971 : CertTree := (.conflictDup 0 3 8 11)
theorem t180971_ok : checkTreeNode 12 85 13 [2,1,12,7,0,8,10,0,6,5,4] [] [] t180971 = true := by
  decide +kernel
def t180970 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t180970_ok : checkTreeNode 12 85 13 [2,1,0,7,0,8,10,0,6,5,4] [12] [] t180970 = true := by
  decide +kernel
def t180969 : CertTree := (.conflictDup 4 6 7 9)
theorem t180969_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,0,12,6,5,4] [] [] t180969 = true := by
  decide +kernel
def t180968 : CertTree := (.branch false t199038 [(2,t199039),(7,t199040)])
theorem t180968_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,12,0,6,5,4] [] [] t180968 = true := by
  dsimp only [t180968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199038_ok,t199039_ok,t199040_ok]
  decide +kernel
def t180967 : CertTree := (.conflictDup 0 3 8 11)
theorem t180967_ok : checkTreeNode 12 85 13 [2,1,12,7,10,8,0,0,6,5,4] [] [] t180967 = true := by
  decide +kernel
def t180966 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t180966_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,0,0,6,5,4] [12] [] t180966 = true := by
  decide +kernel
def t150022 : CertTree := (.branch false t181023 [(2,t181024),(3,t181025),(6,t181026)])
theorem t150022_ok : checkTreeNode 12 85 12 [4,1,0,0,2,6,0,9,11,7,3] [] [] t150022 = true := by
  dsimp only [t150022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181023_ok,t181024_ok,t181025_ok,t181026_ok]
  decide +kernel
def t150021 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e252612929134618830c2),(2,p 0xb92940d1c318818c2),(1,p 0x25290e18c4)] [])
theorem t150021_ok : checkTreeNode 12 85 12 [4,1,0,0,2,6,11,9,0,7,3] [] [] t150021 = true := by
  decide +kernel
def t150020 : CertTree := (.dual 9998 [(769,p 0x5cb4a0a90730839439c834618828c2),(769,p 0x52521ce70e18c4),(2308,p 0x94a439ce)] [])
theorem t150020_ok : checkTreeNode 12 85 12 [4,1,0,11,2,6,0,9,0,7,3] [] [] t150020 = true := by
  decide +kernel
def t150019 : CertTree := (.dual 2 [(1,p 0x12948739c2908),(1,p 0x94a439ce)] [])
theorem t150019_ok : checkTreeNode 12 85 12 [4,1,11,0,2,6,0,9,0,7,3] [] [] t150019 = true := by
  decide +kernel
def t150018 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150018_ok : checkTreeNode 12 85 12 [4,1,0,0,2,6,0,9,0,7,3] [11] [] t150018 = true := by
  decide +kernel
def t149947 : CertTree := (.branch false t181002 [(2,t181003),(5,t181004),(7,t181005)])
theorem t149947_ok : checkTreeNode 12 85 12 [2,1,0,10,8,0,7,0,6,5,4] [] [] t149947 = true := by
  dsimp only [t149947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181002_ok,t181003_ok,t181004_ok,t181005_ok]
  decide +kernel
def t149946 : CertTree := (.branch false t180998 [(2,t180999),(4,t181000),(7,t181001)])
theorem t149946_ok : checkTreeNode 12 85 12 [2,1,0,8,0,10,7,0,6,5,4] [] [] t149946 = true := by
  dsimp only [t149946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180998_ok,t180999_ok,t181000_ok,t181001_ok]
  decide +kernel
def t149945 : CertTree := (.branch false t180994 [(2,t180995),(5,t180996),(7,t180997)])
theorem t149945_ok : checkTreeNode 12 85 12 [2,1,0,8,10,0,7,0,6,5,4] [] [] t149945 = true := by
  dsimp only [t149945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180994_ok,t180995_ok,t180996_ok,t180997_ok]
  decide +kernel
def t149944 : CertTree := (.branch false t180990 [(2,t180991),(4,t180992),(7,t180993)])
theorem t149944_ok : checkTreeNode 12 85 12 [2,1,0,8,0,7,10,0,6,5,4] [] [] t149944 = true := by
  dsimp only [t149944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180990_ok,t180991_ok,t180992_ok,t180993_ok]
  decide +kernel
def t149943 : CertTree := (.branch false t180986 [(2,t180987),(6,t180988),(7,t180989)])
theorem t149943_ok : checkTreeNode 12 85 12 [2,1,0,8,10,7,0,0,6,5,4] [] [] t149943 = true := by
  dsimp only [t149943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180986_ok,t180987_ok,t180988_ok,t180989_ok]
  decide +kernel
def t149942 : CertTree := (.branch false t180982 [(2,t180983),(5,t180984),(7,t180985)])
theorem t149942_ok : checkTreeNode 12 85 12 [2,1,0,10,7,0,8,0,6,5,4] [] [] t149942 = true := by
  dsimp only [t149942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180982_ok,t180983_ok,t180984_ok,t180985_ok]
  decide +kernel
def t149941 : CertTree := (.branch false t180978 [(2,t180979),(4,t180980),(7,t180981)])
theorem t149941_ok : checkTreeNode 12 85 12 [2,1,0,7,0,10,8,0,6,5,4] [] [] t149941 = true := by
  dsimp only [t149941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180978_ok,t180979_ok,t180980_ok,t180981_ok]
  decide +kernel
def t149940 : CertTree := (.branch false t180974 [(2,t180975),(5,t180976),(7,t180977)])
theorem t149940_ok : checkTreeNode 12 85 12 [2,1,0,7,10,0,8,0,6,5,4] [] [] t149940 = true := by
  dsimp only [t149940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180974_ok,t180975_ok,t180976_ok,t180977_ok]
  decide +kernel
def t149939 : CertTree := (.branch false t180970 [(2,t180971),(4,t180972),(7,t180973)])
theorem t149939_ok : checkTreeNode 12 85 12 [2,1,0,7,0,8,10,0,6,5,4] [] [] t149939 = true := by
  dsimp only [t149939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180970_ok,t180971_ok,t180972_ok,t180973_ok]
  decide +kernel
def t149938 : CertTree := (.branch false t180966 [(2,t180967),(6,t180968),(7,t180969)])
theorem t149938_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,0,0,6,5,4] [] [] t149938 = true := by
  dsimp only [t149938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180966_ok,t180967_ok,t180968_ok,t180969_ok]
  decide +kernel
def t110599 : CertTree := (.branch false t150018 [(2,t150019),(3,t150020),(6,t150021),(8,t150022)])
theorem t110599_ok : checkTreeNode 12 85 11 [4,1,0,0,2,6,0,9,0,7,3] [] [] t110599 = true := by
  dsimp only [t110599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150018_ok,t150019_ok,t150020_ok,t150021_ok,t150022_ok]
  decide +kernel
def t110556 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t110556_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,7,10,6,5,4] [] [] t110556 = true := by
  decide +kernel
def t110555 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t110555_ok : checkTreeNode 12 85 11 [2,1,0,0,8,10,7,0,6,5,4] [] [] t110555 = true := by
  decide +kernel
def t110554 : CertTree := (.advance 8 10 t149947)
theorem t110554_ok : checkTreeNode 12 85 11 [2,1,0,10,8,0,7,0,6,5,4] [] [] t110554 = true := by
  dsimp only [t110554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149947_ok]
  decide +kernel
def t110553 : CertTree := (.conflictDup 1 3 8 10)
theorem t110553_ok : checkTreeNode 12 85 11 [2,1,10,0,8,0,7,0,6,5,4] [] [] t110553 = true := by
  decide +kernel
def t110552 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110552_ok : checkTreeNode 12 85 11 [2,1,0,0,8,0,7,0,6,5,4] [10] [] t110552 = true := by
  decide +kernel
def t110551 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t110551_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,7,10,6,5,4] [] [] t110551 = true := by
  decide +kernel
def t110550 : CertTree := (.advance 8 10 t149946)
theorem t110550_ok : checkTreeNode 12 85 11 [2,1,0,8,0,10,7,0,6,5,4] [] [] t110550 = true := by
  dsimp only [t110550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149946_ok]
  decide +kernel
def t110549 : CertTree := (.advance 8 10 t149945)
theorem t110549_ok : checkTreeNode 12 85 11 [2,1,0,8,10,0,7,0,6,5,4] [] [] t110549 = true := by
  dsimp only [t110549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149945_ok]
  decide +kernel
def t110548 : CertTree := (.conflictDup 1 3 8 10)
theorem t110548_ok : checkTreeNode 12 85 11 [2,1,10,8,0,0,7,0,6,5,4] [] [] t110548 = true := by
  decide +kernel
def t110547 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110547_ok : checkTreeNode 12 85 11 [2,1,0,8,0,0,7,0,6,5,4] [10] [] t110547 = true := by
  decide +kernel
def t110546 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t110546_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,10,6,5,4] [] [] t110546 = true := by
  decide +kernel
def t110545 : CertTree := (.advance 8 10 t149944)
theorem t110545_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,10,0,6,5,4] [] [] t110545 = true := by
  dsimp only [t110545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149944_ok]
  decide +kernel
def t110544 : CertTree := (.advance 8 10 t149943)
theorem t110544_ok : checkTreeNode 12 85 11 [2,1,0,8,10,7,0,0,6,5,4] [] [] t110544 = true := by
  dsimp only [t110544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149943_ok]
  decide +kernel
def t110543 : CertTree := (.conflictDup 1 3 8 10)
theorem t110543_ok : checkTreeNode 12 85 11 [2,1,10,8,0,7,0,0,6,5,4] [] [] t110543 = true := by
  decide +kernel
def t110542 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110542_ok : checkTreeNode 12 85 11 [2,1,0,8,0,7,0,0,6,5,4] [10] [] t110542 = true := by
  decide +kernel
def t110541 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t110541_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,8,10,6,5,4] [] [] t110541 = true := by
  decide +kernel
def t110540 : CertTree := (.dual 10000 [(3333,p 0x990838b1c318818c2),(3334,p 0x2108)] [])
theorem t110540_ok : checkTreeNode 12 85 11 [2,1,0,0,7,10,8,0,6,5,4] [] [] t110540 = true := by
  decide +kernel
def t110539 : CertTree := (.advance 8 10 t149942)
theorem t110539_ok : checkTreeNode 12 85 11 [2,1,0,10,7,0,8,0,6,5,4] [] [] t110539 = true := by
  dsimp only [t110539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149942_ok]
  decide +kernel
def t110538 : CertTree := (.conflictDup 1 3 8 10)
theorem t110538_ok : checkTreeNode 12 85 11 [2,1,10,0,7,0,8,0,6,5,4] [] [] t110538 = true := by
  decide +kernel
def t110537 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110537_ok : checkTreeNode 12 85 11 [2,1,0,0,7,0,8,0,6,5,4] [10] [] t110537 = true := by
  decide +kernel
def t110536 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t110536_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,8,10,6,5,4] [] [] t110536 = true := by
  decide +kernel
def t110535 : CertTree := (.advance 8 10 t149941)
theorem t110535_ok : checkTreeNode 12 85 11 [2,1,0,7,0,10,8,0,6,5,4] [] [] t110535 = true := by
  dsimp only [t110535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149941_ok]
  decide +kernel
def t110534 : CertTree := (.advance 8 10 t149940)
theorem t110534_ok : checkTreeNode 12 85 11 [2,1,0,7,10,0,8,0,6,5,4] [] [] t110534 = true := by
  dsimp only [t110534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149940_ok]
  decide +kernel
def t110533 : CertTree := (.conflictDup 1 3 8 10)
theorem t110533_ok : checkTreeNode 12 85 11 [2,1,10,7,0,0,8,0,6,5,4] [] [] t110533 = true := by
  decide +kernel
def t110532 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t110532_ok : checkTreeNode 12 85 11 [2,1,0,7,0,0,8,0,6,5,4] [10] [] t110532 = true := by
  decide +kernel
def t110531 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t110531_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,0,10,6,5,4] [] [] t110531 = true := by
  decide +kernel
def t110530 : CertTree := (.advance 8 10 t149939)
theorem t110530_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,10,0,6,5,4] [] [] t110530 = true := by
  dsimp only [t110530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149939_ok]
  decide +kernel
def t110529 : CertTree := (.advance 8 10 t149938)
theorem t110529_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,0,0,6,5,4] [] [] t110529 = true := by
  dsimp only [t110529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149938_ok]
  decide +kernel
def t110528 : CertTree := (.conflictDup 1 3 8 10)
theorem t110528_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,0,0,6,5,4] [] [] t110528 = true := by
  decide +kernel
def t110527 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t110527_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,0,0,6,5,4] [10] [] t110527 = true := by
  decide +kernel
def t72540 : CertTree := (.conflictDup 6 8 8 10)
theorem t72540_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,6,9,8,7,3] [] [] t72540 = true := by
  decide +kernel
def t72539 : CertTree := (.conflictDup 5 7 8 10)
theorem t72539_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,6,0,8,7,3] [] [] t72539 = true := by
  decide +kernel
def t72538 : CertTree := (.dual 9 [(1,p 0x2e520e44831439882c518828c2),(1,p 0x318c)] [])
theorem t72538_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,6,0,8,7,3] [] [] t72538 = true := by
  decide +kernel
def t72537 : CertTree := (.conflictDup 1 3 9 11)
theorem t72537_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,6,0,8,7,3] [] [] t72537 = true := by
  decide +kernel
def t72536 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72536_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,6,0,8,7,3] [9] [] t72536 = true := by
  decide +kernel
def t72535 : CertTree := (.dual 9999 [(476,p 0x890628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t72535_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,6,8,9,7,3] [] [] t72535 = true := by
  decide +kernel
def t72534 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e2d261492913c718830c2),(2,p 0x16948b1c318818c2)] [])
theorem t72534_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,6,8,0,7,3] [] [] t72534 = true := by
  decide +kernel
def t72533 : CertTree := (.dual 10000 [(233,p 0x5cb4a05a4e4c8314398834618828c2),(465,p 0x5cb4a05a4e4c8314398834518828c2),(232,p 0x5cb4a0524e448314398834518828c2),(233,p 0xb92940d18c50e18c4),(116,p 0x29291a318a)] [])
theorem t72533_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,6,8,0,7,3] [] [] t72533 = true := by
  decide +kernel
def t72532 : CertTree := (.conflictDup 1 3 9 11)
theorem t72532_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,6,8,0,7,3] [] [] t72532 = true := by
  decide +kernel
def t72531 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72531_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,6,8,0,7,3] [9] [] t72531 = true := by
  decide +kernel
def t72530 : CertTree := (.conflictDup 6 8 8 10)
theorem t72530_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,6,9,7,8,3] [] [] t72530 = true := by
  decide +kernel
def t72529 : CertTree := (.conflictDup 4 6 9 11)
theorem t72529_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,6,0,7,8,3] [] [] t72529 = true := by
  decide +kernel
def t72528 : CertTree := (.conflictDup 3 5 9 11)
theorem t72528_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,6,0,7,8,3] [] [] t72528 = true := by
  decide +kernel
def t72527 : CertTree := (.dual 9999 [(588,p 0x2a4a0e3c731468a41852082902),(2353,p 0x26420e3c63142908)] [])
theorem t72527_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,6,0,7,8,3] [] [] t72527 = true := by
  decide +kernel
def t72526 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72526_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,6,0,7,8,3] [9] [] t72526 = true := by
  decide +kernel
def t72525 : CertTree := (.dual 10000 [(3333,p 0x4cf1ce60e728d1c318818c2),(3334,p 0x4210)] [])
theorem t72525_ok : checkTreeNode 12 85 10 [4,1,0,0,2,6,0,0,9,7,3] [] [] t72525 = true := by
  decide +kernel
def t72524 : CertTree := (.advance 9 11 t110599)
theorem t72524_ok : checkTreeNode 12 85 10 [4,1,0,0,2,6,0,9,0,7,3] [] [] t72524 = true := by
  dsimp only [t72524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110599_ok]
  decide +kernel
def t72523 : CertTree := (.dual 20 [(1,p 0xbae5a0e2d061482913c718830c2),(2,p 0x2e890838b1c318818c2)] [])
theorem t72523_ok : checkTreeNode 12 85 10 [4,1,0,0,2,6,9,0,0,7,3] [] [] t72523 = true := by
  decide +kernel
def t72522 : CertTree := (.dual 5000 [(263,p 0xbae990730839439c834618828c2),(1053,p 0x5d11ce70e18c4),(1842,p 0x2239ce)] [])
theorem t72522_ok : checkTreeNode 12 85 10 [4,1,0,9,2,6,0,0,0,7,3] [] [] t72522 = true := by
  decide +kernel
def t72521 : CertTree := (.conflictDup 1 3 9 11)
theorem t72521_ok : checkTreeNode 12 85 10 [4,1,9,0,2,6,0,0,0,7,3] [] [] t72521 = true := by
  decide +kernel
def t72520 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t72520_ok : checkTreeNode 12 85 10 [4,1,0,0,2,6,0,0,0,7,3] [9] [] t72520 = true := by
  decide +kernel
def t72471 : CertTree := (.branch false t110552 [(2,t110553),(3,t110554),(5,t110555),(7,t110556)])
theorem t72471_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,7,0,6,5,4] [] [] t72471 = true := by
  dsimp only [t72471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110552_ok,t110553_ok,t110554_ok,t110555_ok,t110556_ok]
  decide +kernel
def t72470 : CertTree := (.branch false t110547 [(2,t110548),(4,t110549),(5,t110550),(7,t110551)])
theorem t72470_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,7,0,6,5,4] [] [] t72470 = true := by
  dsimp only [t72470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110547_ok,t110548_ok,t110549_ok,t110550_ok,t110551_ok]
  decide +kernel
def t72469 : CertTree := (.branch false t110542 [(2,t110543),(4,t110544),(6,t110545),(7,t110546)])
theorem t72469_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,0,6,5,4] [] [] t72469 = true := by
  dsimp only [t72469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110542_ok,t110543_ok,t110544_ok,t110545_ok,t110546_ok]
  decide +kernel
def t72468 : CertTree := (.branch false t110537 [(2,t110538),(3,t110539),(5,t110540),(7,t110541)])
theorem t72468_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,8,0,6,5,4] [] [] t72468 = true := by
  dsimp only [t72468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110537_ok,t110538_ok,t110539_ok,t110540_ok,t110541_ok]
  decide +kernel
def t72467 : CertTree := (.branch false t110532 [(2,t110533),(4,t110534),(5,t110535),(7,t110536)])
theorem t72467_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,8,0,6,5,4] [] [] t72467 = true := by
  dsimp only [t72467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110532_ok,t110533_ok,t110534_ok,t110535_ok,t110536_ok]
  decide +kernel
def t72466 : CertTree := (.branch false t110527 [(2,t110528),(4,t110529),(6,t110530),(7,t110531)])
theorem t72466_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,0,0,6,5,4] [] [] t72466 = true := by
  dsimp only [t72466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110527_ok,t110528_ok,t110529_ok,t110530_ok,t110531_ok]
  decide +kernel
def t39077 : CertTree := (.branch false t72536 [(2,t72537),(3,t72538),(5,t72539),(7,t72540)])
theorem t39077_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,6,0,8,7,3] [] [] t39077 = true := by
  dsimp only [t39077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72536_ok,t72537_ok,t72538_ok,t72539_ok,t72540_ok]
  decide +kernel
def t39076 : CertTree := (.branch false t72531 [(2,t72532),(3,t72533),(5,t72534),(8,t72535)])
theorem t39076_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,6,8,0,7,3] [] [] t39076 = true := by
  dsimp only [t39076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72531_ok,t72532_ok,t72533_ok,t72534_ok,t72535_ok]
  decide +kernel
def t39075 : CertTree := (.conflictDup 4 6 9 11)
theorem t39075_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,6,0,0,7,3] [] [] t39075 = true := by
  decide +kernel
def t39074 : CertTree := (.conflictDup 3 5 9 11)
theorem t39074_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,6,0,0,7,3] [] [] t39074 = true := by
  decide +kernel
def t39073 : CertTree := (.dual 20 [(2,p 0xbae4a0e44831468a41852082902),(1,p 0xba2420e3c73142908),(2,p 0x4c8420318c),(1,p 0x4a52)] [])
theorem t39073_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,6,0,0,7,3] [] [] t39073 = true := by
  decide +kernel
def t39072 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t39072_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,6,0,0,7,3] [8] [] t39072 = true := by
  decide +kernel
def t39071 : CertTree := (.branch false t72526 [(2,t72527),(3,t72528),(5,t72529),(7,t72530)])
theorem t39071_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,6,0,7,8,3] [] [] t39071 = true := by
  dsimp only [t39071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72526_ok,t72527_ok,t72528_ok,t72529_ok,t72530_ok]
  decide +kernel
def t39070 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t39070_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,6,8,7,0,3] [] [] t39070 = true := by
  decide +kernel
def t39069 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t39069_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,6,0,7,0,3] [] [] t39069 = true := by
  decide +kernel
def t39068 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t39068_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,6,0,7,0,3] [] [] t39068 = true := by
  decide +kernel
def t39067 : CertTree := (.dual 11 [(1,p 0x172d492e4a0e44831468a41852082902),(1,p 0x172d4926420e3c73142908),(1,p 0x5294)] [])
theorem t39067_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,6,0,7,0,3] [] [] t39067 = true := by
  decide +kernel
def t39066 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39066_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,6,0,7,0,3] [8] [] t39066 = true := by
  decide +kernel
def t39065 : CertTree := (.branch false t72520 [(2,t72521),(3,t72522),(6,t72523),(7,t72524),(8,t72525)])
theorem t39065_ok : checkTreeNode 12 85 9 [4,1,0,0,2,6,0,0,0,7,3] [] [] t39065 = true := by
  dsimp only [t39065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72520_ok,t72521_ok,t72522_ok,t72523_ok,t72524_ok,t72525_ok]
  decide +kernel
def t39003 : CertTree := (.conflictDup 6 8 8 11)
theorem t39003_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,8,6,5,4] [] [] t39003 = true := by
  decide +kernel
def t39002 : CertTree := (.conflictDup 5 7 8 11)
theorem t39002_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,7,0,6,5,4] [] [] t39002 = true := by
  decide +kernel
def t39001 : CertTree := (.advance 9 11 t72471)
theorem t39001_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,7,0,6,5,4] [] [] t39001 = true := by
  dsimp only [t39001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72471_ok]
  decide +kernel
def t39000 : CertTree := (.advance 9 11 t72470)
theorem t39000_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,7,0,6,5,4] [] [] t39000 = true := by
  dsimp only [t39000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72470_ok]
  decide +kernel
def t38999 : CertTree := (.conflictDup 1 3 9 11)
theorem t38999_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,7,0,6,5,4] [] [] t38999 = true := by
  decide +kernel
def t38998 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t38998_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,7,0,6,5,4] [8] [] t38998 = true := by
  decide +kernel
def t38997 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t38997_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,8,6,5,4] [] [] t38997 = true := by
  decide +kernel
def t38996 : CertTree := (.conflictDup 5 7 8 11)
theorem t38996_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,0,6,5,4] [] [] t38996 = true := by
  decide +kernel
def t38995 : CertTree := (.conflictDup 4 6 8 11)
theorem t38995_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,0,6,5,4] [] [] t38995 = true := by
  decide +kernel
def t38994 : CertTree := (.advance 9 11 t72469)
theorem t38994_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,0,6,5,4] [] [] t38994 = true := by
  dsimp only [t38994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72469_ok]
  decide +kernel
def t38993 : CertTree := (.conflictDup 1 3 9 11)
theorem t38993_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,0,6,5,4] [] [] t38993 = true := by
  decide +kernel
def t38992 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t38992_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,0,6,5,4] [8] [] t38992 = true := by
  decide +kernel
def t38991 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t38991_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,8,6,5,4] [] [] t38991 = true := by
  decide +kernel
def t38990 : CertTree := (.advance 9 11 t72468)
theorem t38990_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,0,6,5,4] [] [] t38990 = true := by
  dsimp only [t38990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72468_ok]
  decide +kernel
def t38989 : CertTree := (.conflictDup 4 6 8 11)
theorem t38989_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,0,6,5,4] [] [] t38989 = true := by
  decide +kernel
def t38988 : CertTree := (.conflictDup 3 5 8 11)
theorem t38988_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,0,6,5,4] [] [] t38988 = true := by
  decide +kernel
def t38987 : CertTree := (.conflictDup 1 3 9 11)
theorem t38987_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,0,6,5,4] [] [] t38987 = true := by
  decide +kernel
def t38986 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t38986_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,0,6,5,4] [8] [] t38986 = true := by
  decide +kernel
def t38985 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t38985_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,8,6,5,4] [] [] t38985 = true := by
  decide +kernel
def t38984 : CertTree := (.advance 9 11 t72467)
theorem t38984_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,8,0,6,5,4] [] [] t38984 = true := by
  dsimp only [t38984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72467_ok]
  decide +kernel
def t38983 : CertTree := (.advance 9 11 t72466)
theorem t38983_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,0,0,6,5,4] [] [] t38983 = true := by
  dsimp only [t38983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72466_ok]
  decide +kernel
def t38982 : CertTree := (.conflictDup 3 5 8 11)
theorem t38982_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,0,0,6,5,4] [] [] t38982 = true := by
  decide +kernel
def t38981 : CertTree := (.conflictDup 1 3 9 11)
theorem t38981_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,0,0,6,5,4] [] [] t38981 = true := by
  decide +kernel
def t38980 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t38980_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,0,0,6,5,4] [8] [] t38980 = true := by
  decide +kernel
def t19386 : CertTree := (.branch false t39072 [(2,t39073),(3,t39074),(5,t39075),(7,t39076),(8,t39077)])
theorem t19386_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,6,0,0,7,3] [] [] t19386 = true := by
  dsimp only [t19386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39072_ok,t39073_ok,t39074_ok,t39075_ok,t39076_ok,t39077_ok]
  decide +kernel
def t19385 : CertTree := (.branch false t39066 [(2,t39067),(3,t39068),(5,t39069),(7,t39070),(9,t39071)])
theorem t19385_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,6,0,7,0,3] [] [] t19385 = true := by
  dsimp only [t19385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39066_ok,t39067_ok,t39068_ok,t39069_ok,t39070_ok,t39071_ok]
  decide +kernel
def t19384 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t19384_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,6,7,0,0,3] [] [] t19384 = true := by
  decide +kernel
def t19383 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t19383_ok : checkTreeNode 12 85 8 [4,1,0,0,2,7,6,0,0,0,3] [] [] t19383 = true := by
  decide +kernel
def t19382 : CertTree := (.dual 10003 [(769,p 0x2ebae5a0e4c8314398834518828c2),(257,p 0x2ebaa4a0e44731439882c518828c2),(512,p 0x5494a4318c)] [])
theorem t19382_ok : checkTreeNode 12 85 8 [4,1,0,7,2,0,6,0,0,0,3] [] [] t19382 = true := by
  decide +kernel
def t19381 : CertTree := (.dual 9999 [(345,p 0x2ebae5a0e4c831478c41852082902),(689,p 0x2ebaa4a0e44831468a41852082902),(863,p 0x5d321081a318a),(517,p 0xba64210),(1034,p 0x2a4a52)] [])
theorem t19381_ok : checkTreeNode 12 85 8 [4,1,7,0,2,0,6,0,0,0,3] [] [] t19381 = true := by
  decide +kernel
def t19380 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t19380_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,6,0,0,0,3] [7] [] t19380 = true := by
  decide +kernel
def t19379 : CertTree := (.advance 4 6 t39065)
theorem t19379_ok : checkTreeNode 12 85 8 [4,1,0,0,2,6,0,0,0,7,3] [] [] t19379 = true := by
  dsimp only [t19379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39065_ok]
  decide +kernel
def t19378 : CertTree := (.dual 10002 [(513,p 0x2e5a925d724e612728f34618830c2),(513,p 0x2e5a925511ce60e728d1c318818c2),(256,p 0x2e5a924cf1ce60e728d1c318818c2),(513,p 0x172d492678e730b1c318818c2),(256,p 0xa5284210)] [])
theorem t19378_ok : checkTreeNode 12 85 8 [4,1,0,0,2,6,0,0,7,0,3] [] [] t19378 = true := by
  decide +kernel
def t19377 : CertTree := (.dual 10004 [(732,p 0x2eb96941724e612728f34618830c2),(244,p 0x2eb9294111ce60e728b1c318818c2),(244,p 0x2e4a521ce70e18c4),(731,p 0x2a4a52),(1951,p 0x5294)] [])
theorem t19377_ok : checkTreeNode 12 85 8 [4,1,0,0,2,6,0,7,0,0,3] [] [] t19377 = true := by
  decide +kernel
def t19376 : CertTree := (.dual 5003 [(195,p 0x2ebae5a0e2d061682933c718838c2),(552,p 0xbae890838b1c318818c2),(97,p 0xba6890838b1c318818c2),(65,p 0x174d121071618c6),(65,p 0x5d321081218c6)] [])
theorem t19376_ok : checkTreeNode 12 85 8 [4,1,0,0,2,6,7,0,0,0,3] [] [] t19376 = true := by
  decide +kernel
def t19375 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0x2e9a239ce),(1666,p 0x2a4a52)] [])
theorem t19375_ok : checkTreeNode 12 85 8 [4,1,0,7,2,6,0,0,0,0,3] [] [] t19375 = true := by
  decide +kernel
def t19374 : CertTree := (.conflictDup 1 3 4 6)
theorem t19374_ok : checkTreeNode 12 85 8 [4,1,7,0,2,6,0,0,0,0,3] [] [] t19374 = true := by
  decide +kernel
def t19373 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19373_ok : checkTreeNode 12 85 8 [4,1,0,0,2,6,0,0,0,0,3] [7] [] t19373 = true := by
  decide +kernel
def t19336 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t19336_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,7,6,5,4] [] [] t19336 = true := by
  decide +kernel
def t19335 : CertTree := (.branch false t38998 [(2,t38999),(3,t39000),(4,t39001),(5,t39002),(7,t39003)])
theorem t19335_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,0,6,5,4] [] [] t19335 = true := by
  dsimp only [t19335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38998_ok,t38999_ok,t39000_ok,t39001_ok,t39002_ok,t39003_ok]
  decide +kernel
def t19334 : CertTree := (.branch false t38992 [(2,t38993),(3,t38994),(4,t38995),(6,t38996),(7,t38997)])
theorem t19334_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,0,6,5,4] [] [] t19334 = true := by
  dsimp only [t19334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38992_ok,t38993_ok,t38994_ok,t38995_ok,t38996_ok,t38997_ok]
  decide +kernel
def t19333 : CertTree := (.branch false t38986 [(2,t38987),(3,t38988),(5,t38989),(6,t38990),(7,t38991)])
theorem t19333_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,0,6,5,4] [] [] t19333 = true := by
  dsimp only [t19333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38986_ok,t38987_ok,t38988_ok,t38989_ok,t38990_ok,t38991_ok]
  decide +kernel
def t19332 : CertTree := (.branch false t38980 [(2,t38981),(4,t38982),(5,t38983),(6,t38984),(7,t38985)])
theorem t19332_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,0,6,5,4] [] [] t19332 = true := by
  dsimp only [t19332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38980_ok,t38981_ok,t38982_ok,t38983_ok,t38984_ok,t38985_ok]
  decide +kernel
def t19331 : CertTree := (.dual 1 [(1,p 0x1e6962108)] [])
theorem t19331_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,0,6,5,4] [] [] t19331 = true := by
  decide +kernel
def t19330 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t19330_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,0,6,5,4] [7] [] t19330 = true := by
  decide +kernel
def t8921 : CertTree := (.branch false t19380 [(2,t19381),(3,t19382),(5,t19383),(7,t19384),(8,t19385),(9,t19386)])
theorem t8921_ok : checkTreeNode 12 85 7 [4,1,0,0,2,0,6,0,0,0,3] [] [] t8921 = true := by
  dsimp only [t8921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19380_ok,t19381_ok,t19382_ok,t19383_ok,t19384_ok,t19385_ok,t19386_ok]
  decide +kernel
def t8920 : CertTree := (.branch false t19373 [(2,t19374),(3,t19375),(6,t19376),(7,t19377),(8,t19378),(9,t19379)])
theorem t8920_ok : checkTreeNode 12 85 7 [4,1,0,0,2,6,0,0,0,0,3] [] [] t8920 = true := by
  dsimp only [t8920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19373_ok,t19374_ok,t19375_ok,t19376_ok,t19377_ok,t19378_ok,t19379_ok]
  decide +kernel
def t8919 : CertTree := (.dual 40 [(1,p 0x5d75d74c8314418834618830c2),(1,p 0x5d75d74c8314398834518828c2),(2,p 0x5d75d344731439882c518828c2),(3,p 0xbaa89e318c)] [])
theorem t8919_ok : checkTreeNode 12 85 7 [4,1,0,6,2,0,0,0,0,0,3] [] [] t8919 = true := by
  decide +kernel
def t8918 : CertTree := (.dual 40 [(2,p 0x5d75d74c831478c41852082902),(2,p 0x5d75d33c731468a41852082902),(5,p 0x2e9a279a318a),(1,p 0x2e9a239ce)] [])
theorem t8918_ok : checkTreeNode 12 85 7 [4,1,6,0,2,0,0,0,0,0,3] [] [] t8918 = true := by
  decide +kernel
def t8917 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t8917_ok : checkTreeNode 12 85 7 [4,1,0,0,2,0,0,0,0,0,3] [6] [] t8917 = true := by
  decide +kernel
def t8899 : CertTree := (.branch false t19330 [(2,t19331),(3,t19332),(4,t19333),(5,t19334),(6,t19335),(7,t19336)])
theorem t8899_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,0,6,5,4] [] [] t8899 = true := by
  dsimp only [t8899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19330_ok,t19331_ok,t19332_ok,t19333_ok,t19334_ok,t19335_ok,t19336_ok]
  decide +kernel
end Pure12L85
