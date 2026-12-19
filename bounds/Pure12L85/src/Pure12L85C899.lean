import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211104 : CertTree := (.conflictDup 0 4 8 10)
theorem t211104_ok : checkTreeNode 12 85 18 [3,1,12,7,11,10,5,9,17,6,2] [] [] t211104 = true := by
  decide +kernel
def t211103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211103_ok : checkTreeNode 12 85 18 [3,1,12,7,11,10,5,9,0,6,2] [17] [] t211103 = true := by
  decide +kernel
def t210838 : CertTree := (.conflictDup 0 5 7 11)
theorem t210838_ok : checkTreeNode 12 85 17 [3,1,10,12,7,13,5,16,9,6,2] [] [] t210838 = true := by
  decide +kernel
def t210837 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210837_ok : checkTreeNode 12 85 17 [3,1,10,12,7,13,5,0,9,6,2] [16] [] t210837 = true := by
  decide +kernel
def t210836 : CertTree := (.branch false t211103 [(8,t211104)])
theorem t210836_ok : checkTreeNode 12 85 17 [3,1,12,7,11,10,5,9,0,6,2] [] [] t210836 = true := by
  dsimp only [t210836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211103_ok,t211104_ok]
  decide +kernel
def t210032 : CertTree := (.branch false t210837 [(7,t210838)])
theorem t210032_ok : checkTreeNode 12 85 16 [3,1,10,12,7,13,5,0,9,6,2] [] [] t210032 = true := by
  dsimp only [t210032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210837_ok,t210838_ok]
  decide +kernel
def t210031 : CertTree := (.advance 0 3 t210836)
theorem t210031_ok : checkTreeNode 12 85 16 [3,1,12,7,11,10,5,9,0,6,2] [] [] t210031 = true := by
  dsimp only [t210031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210836_ok]
  decide +kernel
def t207403 : CertTree := (.advance 8 10 t210032)
theorem t207403_ok : checkTreeNode 12 85 15 [3,1,10,12,7,13,5,0,9,6,2] [] [] t207403 = true := by
  dsimp only [t207403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210032_ok]
  decide +kernel
def t207402 : CertTree := (.advance 5 7 t210031)
theorem t207402_ok : checkTreeNode 12 85 15 [3,1,12,7,11,10,5,9,0,6,2] [] [] t207402 = true := by
  dsimp only [t207402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210031_ok]
  decide +kernel
def t200093 : CertTree := (.conflictDup 4 6 8 10)
theorem t200093_ok : checkTreeNode 12 85 14 [3,1,0,11,9,10,5,7,13,6,2] [] [] t200093 = true := by
  decide +kernel
def t200092 : CertTree := (.conflictDup 2 4 4 7)
theorem t200092_ok : checkTreeNode 12 85 14 [3,1,13,11,9,10,5,7,0,6,2] [] [] t200092 = true := by
  decide +kernel
def t200091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200091_ok : checkTreeNode 12 85 14 [3,1,0,11,9,10,5,7,0,6,2] [13] [] t200091 = true := by
  decide +kernel
def t200090 : CertTree := (.conflictDup 3 5 8 10)
theorem t200090_ok : checkTreeNode 12 85 14 [3,1,0,10,9,11,5,7,13,6,2] [] [] t200090 = true := by
  decide +kernel
def t200089 : CertTree := (.conflictDup 2 4 5 8)
theorem t200089_ok : checkTreeNode 12 85 14 [3,1,13,10,9,11,5,7,0,6,2] [] [] t200089 = true := by
  decide +kernel
def t200088 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200088_ok : checkTreeNode 12 85 14 [3,1,0,10,9,11,5,7,0,6,2] [13] [] t200088 = true := by
  decide +kernel
def t200087 : CertTree := (.conflictDup 4 6 8 11)
theorem t200087_ok : checkTreeNode 12 85 14 [3,1,0,9,11,10,5,7,13,6,2] [] [] t200087 = true := by
  decide +kernel
def t200086 : CertTree := (.conflictDup 2 4 5 8)
theorem t200086_ok : checkTreeNode 12 85 14 [3,1,13,9,11,10,5,7,0,6,2] [] [] t200086 = true := by
  decide +kernel
def t200085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200085_ok : checkTreeNode 12 85 14 [3,1,0,9,11,10,5,7,0,6,2] [13] [] t200085 = true := by
  decide +kernel
def t200084 : CertTree := (.conflictDup 4 6 8 11)
theorem t200084_ok : checkTreeNode 12 85 14 [3,1,0,9,10,11,5,7,13,6,2] [] [] t200084 = true := by
  decide +kernel
def t200083 : CertTree := (.conflictDup 1 4 5 8)
theorem t200083_ok : checkTreeNode 12 85 14 [3,1,13,9,10,11,5,7,0,6,2] [] [] t200083 = true := by
  decide +kernel
def t200082 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200082_ok : checkTreeNode 12 85 14 [3,1,0,9,10,11,5,7,0,6,2] [13] [] t200082 = true := by
  decide +kernel
def t200081 : CertTree := (.conflictDup 4 6 7 9)
theorem t200081_ok : checkTreeNode 12 85 14 [3,1,0,10,13,7,5,11,9,6,2] [] [] t200081 = true := by
  decide +kernel
def t200080 : CertTree := (.conflictDup 0 3 8 11)
theorem t200080_ok : checkTreeNode 12 85 14 [3,1,13,10,0,7,5,11,9,6,2] [] [] t200080 = true := by
  decide +kernel
def t200079 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200079_ok : checkTreeNode 12 85 14 [3,1,0,10,0,7,5,11,9,6,2] [13] [] t200079 = true := by
  decide +kernel
def t200078 : CertTree := (.conflictDup 3 6 7 10)
theorem t200078_ok : checkTreeNode 12 85 14 [3,1,0,10,11,7,5,13,9,6,2] [] [] t200078 = true := by
  decide +kernel
def t200077 : CertTree := (.conflictDup 0 3 8 11)
theorem t200077_ok : checkTreeNode 12 85 14 [3,1,13,10,11,7,5,0,9,6,2] [] [] t200077 = true := by
  decide +kernel
def t200076 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200076_ok : checkTreeNode 12 85 14 [3,1,0,10,11,7,5,0,9,6,2] [13] [] t200076 = true := by
  decide +kernel
def t200075 : CertTree := (.conflictDup 4 6 7 9)
theorem t200075_ok : checkTreeNode 12 85 14 [3,1,0,10,13,7,5,9,11,6,2] [] [] t200075 = true := by
  decide +kernel
def t200074 : CertTree := (.conflictDup 0 3 8 10)
theorem t200074_ok : checkTreeNode 12 85 14 [3,1,13,10,0,7,5,9,11,6,2] [] [] t200074 = true := by
  decide +kernel
def t200073 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200073_ok : checkTreeNode 12 85 14 [3,1,0,10,0,7,5,9,11,6,2] [13] [] t200073 = true := by
  decide +kernel
def t200072 : CertTree := (.conflictDup 4 7 8 11)
theorem t200072_ok : checkTreeNode 12 85 14 [3,1,0,11,9,7,5,10,13,6,2] [] [] t200072 = true := by
  decide +kernel
def t200071 : CertTree := (.dual 10000 [(10000,p 0x4a52)] [])
theorem t200071_ok : checkTreeNode 12 85 14 [3,1,13,11,9,7,5,10,0,6,2] [] [] t200071 = true := by
  decide +kernel
def t200070 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200070_ok : checkTreeNode 12 85 14 [3,1,0,11,9,7,5,10,0,6,2] [13] [] t200070 = true := by
  decide +kernel
def t200069 : CertTree := (.conflictDup 3 6 7 11)
theorem t200069_ok : checkTreeNode 12 85 14 [3,1,0,9,13,7,5,10,11,6,2] [] [] t200069 = true := by
  decide +kernel
def t200068 : CertTree := (.conflictDup 0 3 8 10)
theorem t200068_ok : checkTreeNode 12 85 14 [3,1,13,9,0,7,5,10,11,6,2] [] [] t200068 = true := by
  decide +kernel
def t200067 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200067_ok : checkTreeNode 12 85 14 [3,1,0,9,0,7,5,10,11,6,2] [13] [] t200067 = true := by
  decide +kernel
def t200066 : CertTree := (.conflictDup 4 7 7 9)
theorem t200066_ok : checkTreeNode 12 85 14 [3,1,0,9,11,7,5,10,13,6,2] [] [] t200066 = true := by
  decide +kernel
def t200065 : CertTree := (.conflictDup 2 4 5 8)
theorem t200065_ok : checkTreeNode 12 85 14 [3,1,13,9,11,7,5,10,0,6,2] [] [] t200065 = true := by
  decide +kernel
def t200064 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200064_ok : checkTreeNode 12 85 14 [3,1,0,9,11,7,5,10,0,6,2] [13] [] t200064 = true := by
  decide +kernel
def t200063 : CertTree := (.conflictDup 3 5 8 10)
theorem t200063_ok : checkTreeNode 12 85 14 [3,1,0,9,10,7,5,11,13,6,2] [] [] t200063 = true := by
  decide +kernel
def t200062 : CertTree := (.conflictDup 1 4 5 8)
theorem t200062_ok : checkTreeNode 12 85 14 [3,1,13,9,10,7,5,11,0,6,2] [] [] t200062 = true := by
  decide +kernel
def t200061 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200061_ok : checkTreeNode 12 85 14 [3,1,0,9,10,7,5,11,0,6,2] [13] [] t200061 = true := by
  decide +kernel
def t200060 : CertTree := (.conflictDup 1 5 7 11)
theorem t200060_ok : checkTreeNode 12 85 14 [3,1,10,12,7,0,5,13,9,6,2] [] [] t200060 = true := by
  decide +kernel
def t200059 : CertTree := (.advance 0 3 t207403)
theorem t200059_ok : checkTreeNode 12 85 14 [3,1,10,12,7,13,5,0,9,6,2] [] [] t200059 = true := by
  dsimp only [t200059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207403_ok]
  decide +kernel
def t200058 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t200058_ok : checkTreeNode 12 85 14 [3,1,10,12,7,0,5,0,9,6,2] [13] [] t200058 = true := by
  decide +kernel
def t200057 : CertTree := (.conflictDup 5 7 8 11)
theorem t200057_ok : checkTreeNode 12 85 14 [3,1,11,0,7,13,5,9,10,6,2] [] [] t200057 = true := by
  decide +kernel
def t200056 : CertTree := (.conflictDup 1 4 7 10)
theorem t200056_ok : checkTreeNode 12 85 14 [3,1,11,13,7,0,5,9,10,6,2] [] [] t200056 = true := by
  decide +kernel
def t200055 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t200055_ok : checkTreeNode 12 85 14 [3,1,11,0,7,0,5,9,10,6,2] [13] [] t200055 = true := by
  decide +kernel
def t200054 : CertTree := (.conflictDup 2 4 8 11)
theorem t200054_ok : checkTreeNode 12 85 14 [3,1,11,10,7,0,5,9,13,6,2] [] [] t200054 = true := by
  decide +kernel
def t200053 : CertTree := (.conflictDup 0 4 4 7)
theorem t200053_ok : checkTreeNode 12 85 14 [3,1,11,10,7,13,5,9,0,6,2] [] [] t200053 = true := by
  decide +kernel
def t200052 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200052_ok : checkTreeNode 12 85 14 [3,1,11,10,7,0,5,9,0,6,2] [13] [] t200052 = true := by
  decide +kernel
def t200051 : CertTree := (.conflictDup 2 4 8 10)
theorem t200051_ok : checkTreeNode 12 85 14 [3,1,10,9,7,0,5,12,13,6,2] [] [] t200051 = true := by
  decide +kernel
def t200050 : CertTree := (.conflictDup 0 5 5 8)
theorem t200050_ok : checkTreeNode 12 85 14 [3,1,10,9,7,13,5,12,0,6,2] [] [] t200050 = true := by
  decide +kernel
def t200049 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200049_ok : checkTreeNode 12 85 14 [3,1,10,9,7,0,5,12,0,6,2] [13] [] t200049 = true := by
  decide +kernel
def t200048 : CertTree := (.advance 6 8 t207402)
theorem t200048_ok : checkTreeNode 12 85 14 [3,1,12,7,11,10,5,9,0,6,2] [] [] t200048 = true := by
  dsimp only [t200048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207402_ok]
  decide +kernel
def t200047 : CertTree := (.conflictDup 1 4 8 10)
theorem t200047_ok : checkTreeNode 12 85 14 [3,1,11,7,10,0,5,9,13,6,2] [] [] t200047 = true := by
  decide +kernel
def t200046 : CertTree := (.conflictDup 2 4 5 7)
theorem t200046_ok : checkTreeNode 12 85 14 [3,1,11,7,10,13,5,9,0,6,2] [] [] t200046 = true := by
  decide +kernel
def t200045 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200045_ok : checkTreeNode 12 85 14 [3,1,11,7,10,0,5,9,0,6,2] [13] [] t200045 = true := by
  decide +kernel
def t183049 : CertTree := (.branch false t200091 [(2,t200092),(8,t200093)])
theorem t183049_ok : checkTreeNode 12 85 13 [3,1,0,11,9,10,5,7,0,6,2] [] [] t183049 = true := by
  dsimp only [t183049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200091_ok,t200092_ok,t200093_ok]
  decide +kernel
def t183048 : CertTree := (.branch false t200088 [(2,t200089),(8,t200090)])
theorem t183048_ok : checkTreeNode 12 85 13 [3,1,0,10,9,11,5,7,0,6,2] [] [] t183048 = true := by
  dsimp only [t183048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200088_ok,t200089_ok,t200090_ok]
  decide +kernel
def t183047 : CertTree := (.branch false t200085 [(2,t200086),(8,t200087)])
theorem t183047_ok : checkTreeNode 12 85 13 [3,1,0,9,11,10,5,7,0,6,2] [] [] t183047 = true := by
  dsimp only [t183047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200085_ok,t200086_ok,t200087_ok]
  decide +kernel
def t183046 : CertTree := (.branch false t200082 [(2,t200083),(8,t200084)])
theorem t183046_ok : checkTreeNode 12 85 13 [3,1,0,9,10,11,5,7,0,6,2] [] [] t183046 = true := by
  dsimp only [t183046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200082_ok,t200083_ok,t200084_ok]
  decide +kernel
def t183045 : CertTree := (.branch false t200079 [(2,t200080),(4,t200081)])
theorem t183045_ok : checkTreeNode 12 85 13 [3,1,0,10,0,7,5,11,9,6,2] [] [] t183045 = true := by
  dsimp only [t183045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200079_ok,t200080_ok,t200081_ok]
  decide +kernel
def t183044 : CertTree := (.branch false t200076 [(2,t200077),(7,t200078)])
theorem t183044_ok : checkTreeNode 12 85 13 [3,1,0,10,11,7,5,0,9,6,2] [] [] t183044 = true := by
  dsimp only [t183044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200076_ok,t200077_ok,t200078_ok]
  decide +kernel
def t183043 : CertTree := (.branch false t200073 [(2,t200074),(4,t200075)])
theorem t183043_ok : checkTreeNode 12 85 13 [3,1,0,10,0,7,5,9,11,6,2] [] [] t183043 = true := by
  dsimp only [t183043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200073_ok,t200074_ok,t200075_ok]
  decide +kernel
def t183042 : CertTree := (.branch false t200070 [(2,t200071),(8,t200072)])
theorem t183042_ok : checkTreeNode 12 85 13 [3,1,0,11,9,7,5,10,0,6,2] [] [] t183042 = true := by
  dsimp only [t183042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200070_ok,t200071_ok,t200072_ok]
  decide +kernel
def t183041 : CertTree := (.branch false t200067 [(2,t200068),(4,t200069)])
theorem t183041_ok : checkTreeNode 12 85 13 [3,1,0,9,0,7,5,10,11,6,2] [] [] t183041 = true := by
  dsimp only [t183041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200067_ok,t200068_ok,t200069_ok]
  decide +kernel
def t183040 : CertTree := (.branch false t200064 [(2,t200065),(8,t200066)])
theorem t183040_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,5,10,0,6,2] [] [] t183040 = true := by
  dsimp only [t183040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200064_ok,t200065_ok,t200066_ok]
  decide +kernel
def t183039 : CertTree := (.branch false t200061 [(2,t200062),(8,t200063)])
theorem t183039_ok : checkTreeNode 12 85 13 [3,1,0,9,10,7,5,11,0,6,2] [] [] t183039 = true := by
  dsimp only [t183039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200061_ok,t200062_ok,t200063_ok]
  decide +kernel
def t183038 : CertTree := (.conflictDup 6 8 8 11)
theorem t183038_ok : checkTreeNode 12 85 13 [3,1,10,0,7,0,5,12,9,6,2] [] [] t183038 = true := by
  decide +kernel
def t183037 : CertTree := (.conflictDup 5 7 8 11)
theorem t183037_ok : checkTreeNode 12 85 13 [3,1,10,0,7,12,5,0,9,6,2] [] [] t183037 = true := by
  decide +kernel
def t183036 : CertTree := (.branch false t200058 [(5,t200059),(7,t200060)])
theorem t183036_ok : checkTreeNode 12 85 13 [3,1,10,12,7,0,5,0,9,6,2] [] [] t183036 = true := by
  dsimp only [t183036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200058_ok,t200059_ok,t200060_ok]
  decide +kernel
def t183035 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t183035_ok : checkTreeNode 12 85 13 [3,1,10,0,7,0,5,0,9,6,2] [12] [] t183035 = true := by
  decide +kernel
def t183034 : CertTree := (.branch false t200055 [(3,t200056),(5,t200057)])
theorem t183034_ok : checkTreeNode 12 85 13 [3,1,11,0,7,0,5,9,10,6,2] [] [] t183034 = true := by
  dsimp only [t183034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200055_ok,t200056_ok,t200057_ok]
  decide +kernel
def t183033 : CertTree := (.conflictDup 3 5 8 10)
theorem t183033_ok : checkTreeNode 12 85 13 [3,1,0,11,7,10,5,9,12,6,2] [] [] t183033 = true := by
  decide +kernel
def t183032 : CertTree := (.conflictDup 1 4 5 8)
theorem t183032_ok : checkTreeNode 12 85 13 [3,1,12,11,7,10,5,9,0,6,2] [] [] t183032 = true := by
  decide +kernel
def t183031 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183031_ok : checkTreeNode 12 85 13 [3,1,0,11,7,10,5,9,0,6,2] [12] [] t183031 = true := by
  decide +kernel
def t183030 : CertTree := (.conflictDup 4 6 8 10)
theorem t183030_ok : checkTreeNode 12 85 13 [3,1,0,10,7,11,5,9,12,6,2] [] [] t183030 = true := by
  decide +kernel
def t183029 : CertTree := (.conflictDup 0 3 5 7)
theorem t183029_ok : checkTreeNode 12 85 13 [3,1,12,10,7,11,5,9,0,6,2] [] [] t183029 = true := by
  decide +kernel
def t183028 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183028_ok : checkTreeNode 12 85 13 [3,1,0,10,7,11,5,9,0,6,2] [12] [] t183028 = true := by
  decide +kernel
def t183027 : CertTree := (.branch false t200052 [(5,t200053),(8,t200054)])
theorem t183027_ok : checkTreeNode 12 85 13 [3,1,11,10,7,0,5,9,0,6,2] [] [] t183027 = true := by
  dsimp only [t183027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200052_ok,t200053_ok,t200054_ok]
  decide +kernel
def t183026 : CertTree := (.conflictDup 3 5 8 10)
theorem t183026_ok : checkTreeNode 12 85 13 [3,1,0,11,7,9,5,10,12,6,2] [] [] t183026 = true := by
  decide +kernel
def t183025 : CertTree := (.conflictDup 1 4 5 8)
theorem t183025_ok : checkTreeNode 12 85 13 [3,1,12,11,7,9,5,10,0,6,2] [] [] t183025 = true := by
  decide +kernel
def t183024 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183024_ok : checkTreeNode 12 85 13 [3,1,0,11,7,9,5,10,0,6,2] [12] [] t183024 = true := by
  decide +kernel
def t183023 : CertTree := (.conflictDup 4 6 8 11)
theorem t183023_ok : checkTreeNode 12 85 13 [3,1,0,9,7,12,5,10,11,6,2] [] [] t183023 = true := by
  decide +kernel
def t183022 : CertTree := (.conflictDup 1 5 7 11)
theorem t183022_ok : checkTreeNode 12 85 13 [3,1,12,9,7,0,5,10,11,6,2] [] [] t183022 = true := by
  decide +kernel
def t183021 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183021_ok : checkTreeNode 12 85 13 [3,1,0,9,7,0,5,10,11,6,2] [12] [] t183021 = true := by
  decide +kernel
def t183020 : CertTree := (.conflictDup 1 4 8 11)
theorem t183020_ok : checkTreeNode 12 85 13 [3,1,10,9,7,0,5,0,12,6,2] [] [] t183020 = true := by
  decide +kernel
def t183019 : CertTree := (.branch false t200049 [(5,t200050),(8,t200051)])
theorem t183019_ok : checkTreeNode 12 85 13 [3,1,10,9,7,0,5,12,0,6,2] [] [] t183019 = true := by
  dsimp only [t183019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200049_ok,t200050_ok,t200051_ok]
  decide +kernel
def t183018 : CertTree := (.conflictDup 2 4 4 6)
theorem t183018_ok : checkTreeNode 12 85 13 [3,1,10,9,7,12,5,0,0,6,2] [] [] t183018 = true := by
  decide +kernel
def t183017 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t183017_ok : checkTreeNode 12 85 13 [3,1,10,9,7,0,5,0,0,6,2] [12] [] t183017 = true := by
  decide +kernel
def t183016 : CertTree := (.conflictDup 3 5 8 11)
theorem t183016_ok : checkTreeNode 12 85 13 [3,1,0,7,12,10,5,9,11,6,2] [] [] t183016 = true := by
  decide +kernel
def t183015 : CertTree := (.conflictDup 2 4 8 11)
theorem t183015_ok : checkTreeNode 12 85 13 [3,1,12,7,0,10,5,9,11,6,2] [] [] t183015 = true := by
  decide +kernel
def t183014 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183014_ok : checkTreeNode 12 85 13 [3,1,0,7,0,10,5,9,11,6,2] [12] [] t183014 = true := by
  decide +kernel
def t183013 : CertTree := (.conflictDup 3 5 8 10)
theorem t183013_ok : checkTreeNode 12 85 13 [3,1,0,7,11,10,5,9,12,6,2] [] [] t183013 = true := by
  decide +kernel
def t183012 : CertTree := (.advance 1 3 t200048)
theorem t183012_ok : checkTreeNode 12 85 13 [3,1,12,7,11,10,5,9,0,6,2] [] [] t183012 = true := by
  dsimp only [t183012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200048_ok]
  decide +kernel
def t183011 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183011_ok : checkTreeNode 12 85 13 [3,1,0,7,11,10,5,9,0,6,2] [12] [] t183011 = true := by
  decide +kernel
def t183010 : CertTree := (.conflictDup 4 6 7 9)
theorem t183010_ok : checkTreeNode 12 85 13 [3,1,0,7,10,11,5,9,12,6,2] [] [] t183010 = true := by
  decide +kernel
def t183009 : CertTree := (.conflictDup 0 3 5 7)
theorem t183009_ok : checkTreeNode 12 85 13 [3,1,12,7,10,11,5,9,0,6,2] [] [] t183009 = true := by
  decide +kernel
def t183008 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183008_ok : checkTreeNode 12 85 13 [3,1,0,7,10,11,5,9,0,6,2] [12] [] t183008 = true := by
  decide +kernel
def t183007 : CertTree := (.branch false t200045 [(5,t200046),(8,t200047)])
theorem t183007_ok : checkTreeNode 12 85 13 [3,1,11,7,10,0,5,9,0,6,2] [] [] t183007 = true := by
  dsimp only [t183007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200045_ok,t200046_ok,t200047_ok]
  decide +kernel
def t183006 : CertTree := (.conflictDup 3 5 8 11)
theorem t183006_ok : checkTreeNode 12 85 13 [3,1,0,7,12,9,5,10,11,6,2] [] [] t183006 = true := by
  decide +kernel
def t183005 : CertTree := (.conflictDup 2 4 8 11)
theorem t183005_ok : checkTreeNode 12 85 13 [3,1,12,7,0,9,5,10,11,6,2] [] [] t183005 = true := by
  decide +kernel
def t183004 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183004_ok : checkTreeNode 12 85 13 [3,1,0,7,0,9,5,10,11,6,2] [12] [] t183004 = true := by
  decide +kernel
def t183003 : CertTree := (.conflictDup 4 6 8 11)
theorem t183003_ok : checkTreeNode 12 85 13 [3,1,0,7,11,9,5,10,12,6,2] [] [] t183003 = true := by
  decide +kernel
def t183002 : CertTree := (.conflictDup 1 4 4 6)
theorem t183002_ok : checkTreeNode 12 85 13 [3,1,12,7,11,9,5,10,0,6,2] [] [] t183002 = true := by
  decide +kernel
def t183001 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183001_ok : checkTreeNode 12 85 13 [3,1,0,7,11,9,5,10,0,6,2] [12] [] t183001 = true := by
  decide +kernel
def t183000 : CertTree := (.conflictDup 3 7 7 11)
theorem t183000_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,5,11,12,6,2] [] [] t183000 = true := by
  decide +kernel
def t182999 : CertTree := (.conflictDup 0 3 6 8)
theorem t182999_ok : checkTreeNode 12 85 13 [3,1,12,7,10,9,5,11,0,6,2] [] [] t182999 = true := by
  decide +kernel
def t182998 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182998_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,5,11,0,6,2] [12] [] t182998 = true := by
  decide +kernel
def t182997 : CertTree := (.conflictDup 5 7 8 10)
theorem t182997_ok : checkTreeNode 12 85 13 [3,1,0,7,9,12,5,10,11,6,2] [] [] t182997 = true := by
  decide +kernel
def t182996 : CertTree := (.conflictDup 2 4 8 11)
theorem t182996_ok : checkTreeNode 12 85 13 [3,1,12,7,9,0,5,10,11,6,2] [] [] t182996 = true := by
  decide +kernel
def t182995 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182995_ok : checkTreeNode 12 85 13 [3,1,0,7,9,0,5,10,11,6,2] [12] [] t182995 = true := by
  decide +kernel
def t152944 : CertTree := (.conflictDup 4 6 8 11)
theorem t152944_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,5,7,11,6,2] [] [] t152944 = true := by
  decide +kernel
def t152943 : CertTree := (.conflictDup 3 5 5 8)
theorem t152943_ok : checkTreeNode 12 85 12 [3,1,0,11,10,9,5,7,0,6,2] [] [] t152943 = true := by
  decide +kernel
def t152942 : CertTree := (.conflictDup 1 3 6 8)
theorem t152942_ok : checkTreeNode 12 85 12 [3,1,11,0,10,9,5,7,0,6,2] [] [] t152942 = true := by
  decide +kernel
def t152941 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152941_ok : checkTreeNode 12 85 12 [3,1,0,0,10,9,5,7,0,6,2] [11] [] t152941 = true := by
  decide +kernel
def t152940 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t152940_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,5,7,11,6,2] [] [] t152940 = true := by
  decide +kernel
def t152939 : CertTree := (.conflictDup 3 5 5 8)
theorem t152939_ok : checkTreeNode 12 85 12 [3,1,0,10,11,9,5,7,0,6,2] [] [] t152939 = true := by
  decide +kernel
def t152938 : CertTree := (.conflictDup 1 3 6 8)
theorem t152938_ok : checkTreeNode 12 85 12 [3,1,11,10,0,9,5,7,0,6,2] [] [] t152938 = true := by
  decide +kernel
def t152937 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152937_ok : checkTreeNode 12 85 12 [3,1,0,10,0,9,5,7,0,6,2] [11] [] t152937 = true := by
  decide +kernel
def t152936 : CertTree := (.conflictDup 4 6 8 11)
theorem t152936_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,5,7,11,6,2] [] [] t152936 = true := by
  decide +kernel
def t152935 : CertTree := (.advance 6 8 t183049)
theorem t152935_ok : checkTreeNode 12 85 12 [3,1,0,11,9,10,5,7,0,6,2] [] [] t152935 = true := by
  dsimp only [t152935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183049_ok]
  decide +kernel
def t152934 : CertTree := (.conflictDup 1 3 6 8)
theorem t152934_ok : checkTreeNode 12 85 12 [3,1,11,0,9,10,5,7,0,6,2] [] [] t152934 = true := by
  decide +kernel
def t152933 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152933_ok : checkTreeNode 12 85 12 [3,1,0,0,9,10,5,7,0,6,2] [11] [] t152933 = true := by
  decide +kernel
def t152932 : CertTree := (.conflictDup 3 5 8 11)
theorem t152932_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,5,7,11,6,2] [] [] t152932 = true := by
  decide +kernel
def t152931 : CertTree := (.advance 6 8 t183048)
theorem t152931_ok : checkTreeNode 12 85 12 [3,1,0,10,9,11,5,7,0,6,2] [] [] t152931 = true := by
  dsimp only [t152931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183048_ok]
  decide +kernel
def t152930 : CertTree := (.conflictDup 1 3 6 8)
theorem t152930_ok : checkTreeNode 12 85 12 [3,1,11,10,9,0,5,7,0,6,2] [] [] t152930 = true := by
  decide +kernel
def t152929 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152929_ok : checkTreeNode 12 85 12 [3,1,0,10,9,0,5,7,0,6,2] [11] [] t152929 = true := by
  decide +kernel
def t152928 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t152928_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,5,7,11,6,2] [] [] t152928 = true := by
  decide +kernel
def t152927 : CertTree := (.advance 6 8 t183047)
theorem t152927_ok : checkTreeNode 12 85 12 [3,1,0,9,11,10,5,7,0,6,2] [] [] t152927 = true := by
  dsimp only [t152927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183047_ok]
  decide +kernel
def t152926 : CertTree := (.conflictDup 1 3 6 8)
theorem t152926_ok : checkTreeNode 12 85 12 [3,1,11,9,0,10,5,7,0,6,2] [] [] t152926 = true := by
  decide +kernel
def t152925 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152925_ok : checkTreeNode 12 85 12 [3,1,0,9,0,10,5,7,0,6,2] [11] [] t152925 = true := by
  decide +kernel
def t152924 : CertTree := (.conflictDup 3 5 8 11)
theorem t152924_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,5,7,11,6,2] [] [] t152924 = true := by
  decide +kernel
def t152923 : CertTree := (.advance 6 8 t183046)
theorem t152923_ok : checkTreeNode 12 85 12 [3,1,0,9,10,11,5,7,0,6,2] [] [] t152923 = true := by
  dsimp only [t152923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183046_ok]
  decide +kernel
def t152922 : CertTree := (.conflictDup 1 3 6 8)
theorem t152922_ok : checkTreeNode 12 85 12 [3,1,11,9,10,0,5,7,0,6,2] [] [] t152922 = true := by
  decide +kernel
def t152921 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152921_ok : checkTreeNode 12 85 12 [3,1,0,9,10,0,5,7,0,6,2] [11] [] t152921 = true := by
  decide +kernel
def t152920 : CertTree := (.advance 5 7 t183045)
theorem t152920_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,5,11,9,6,2] [] [] t152920 = true := by
  dsimp only [t152920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183045_ok]
  decide +kernel
def t152919 : CertTree := (.advance 5 7 t183044)
theorem t152919_ok : checkTreeNode 12 85 12 [3,1,0,10,11,7,5,0,9,6,2] [] [] t152919 = true := by
  dsimp only [t152919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183044_ok]
  decide +kernel
def t152918 : CertTree := (.conflictDup 0 3 8 10)
theorem t152918_ok : checkTreeNode 12 85 12 [3,1,11,10,0,7,5,0,9,6,2] [] [] t152918 = true := by
  decide +kernel
def t152917 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152917_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,5,0,9,6,2] [11] [] t152917 = true := by
  decide +kernel
def t152916 : CertTree := (.conflictDup 4 6 8 10)
theorem t152916_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,5,9,11,6,2] [] [] t152916 = true := by
  decide +kernel
def t152915 : CertTree := (.conflictDup 3 5 5 8)
theorem t152915_ok : checkTreeNode 12 85 12 [3,1,0,11,10,7,5,9,0,6,2] [] [] t152915 = true := by
  decide +kernel
def t152914 : CertTree := (.conflictDup 1 3 5 7)
theorem t152914_ok : checkTreeNode 12 85 12 [3,1,11,0,10,7,5,9,0,6,2] [] [] t152914 = true := by
  decide +kernel
def t152913 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152913_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,5,9,0,6,2] [11] [] t152913 = true := by
  decide +kernel
def t152912 : CertTree := (.advance 5 7 t183043)
theorem t152912_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,5,9,11,6,2] [] [] t152912 = true := by
  dsimp only [t152912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183043_ok]
  decide +kernel
def t152911 : CertTree := (.conflictDup 3 5 5 8)
theorem t152911_ok : checkTreeNode 12 85 12 [3,1,0,10,11,7,5,9,0,6,2] [] [] t152911 = true := by
  decide +kernel
def t152910 : CertTree := (.conflictDup 2 4 5 8)
theorem t152910_ok : checkTreeNode 12 85 12 [3,1,11,10,0,7,5,9,0,6,2] [] [] t152910 = true := by
  decide +kernel
def t152909 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152909_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,5,9,0,6,2] [11] [] t152909 = true := by
  decide +kernel
def t152908 : CertTree := (.conflictDup 4 7 7 9)
theorem t152908_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,5,10,11,6,2] [] [] t152908 = true := by
  decide +kernel
def t152907 : CertTree := (.advance 5 7 t183042)
theorem t152907_ok : checkTreeNode 12 85 12 [3,1,0,11,9,7,5,10,0,6,2] [] [] t152907 = true := by
  dsimp only [t152907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183042_ok]
  decide +kernel
def t152906 : CertTree := (.conflictDup 0 3 6 8)
theorem t152906_ok : checkTreeNode 12 85 12 [3,1,11,0,9,7,5,10,0,6,2] [] [] t152906 = true := by
  decide +kernel
def t152905 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152905_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,5,10,0,6,2] [11] [] t152905 = true := by
  decide +kernel
def t152904 : CertTree := (.conflictDup 3 5 8 11)
theorem t152904_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,5,0,11,6,2] [] [] t152904 = true := by
  decide +kernel
def t152903 : CertTree := (.conflictDup 4 6 6 8)
theorem t152903_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,5,11,0,6,2] [] [] t152903 = true := by
  decide +kernel
def t152902 : CertTree := (.conflictDup 1 3 5 7)
theorem t152902_ok : checkTreeNode 12 85 12 [3,1,11,10,9,7,5,0,0,6,2] [] [] t152902 = true := by
  decide +kernel
def t152901 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152901_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,5,0,0,6,2] [11] [] t152901 = true := by
  decide +kernel
def t152900 : CertTree := (.conflictDup 6 8 8 10)
theorem t152900_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,11,10,6,2] [] [] t152900 = true := by
  decide +kernel
def t152899 : CertTree := (.conflictDup 4 6 8 11)
theorem t152899_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,5,0,10,6,2] [] [] t152899 = true := by
  decide +kernel
def t152898 : CertTree := (.conflictDup 1 3 5 7)
theorem t152898_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,5,0,10,6,2] [] [] t152898 = true := by
  decide +kernel
def t152897 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152897_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,0,10,6,2] [11] [] t152897 = true := by
  decide +kernel
def t152896 : CertTree := (.advance 5 7 t183041)
theorem t152896_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,10,11,6,2] [] [] t152896 = true := by
  dsimp only [t152896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183041_ok]
  decide +kernel
def t152895 : CertTree := (.advance 5 7 t183040)
theorem t152895_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,5,10,0,6,2] [] [] t152895 = true := by
  dsimp only [t152895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183040_ok]
  decide +kernel
def t152894 : CertTree := (.conflictDup 0 3 6 8)
theorem t152894_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,5,10,0,6,2] [] [] t152894 = true := by
  decide +kernel
def t152893 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152893_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,10,0,6,2] [11] [] t152893 = true := by
  decide +kernel
def t152892 : CertTree := (.conflictDup 3 5 8 11)
theorem t152892_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,5,0,11,6,2] [] [] t152892 = true := by
  decide +kernel
def t152891 : CertTree := (.advance 5 7 t183039)
theorem t152891_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,5,11,0,6,2] [] [] t152891 = true := by
  dsimp only [t152891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183039_ok]
  decide +kernel
def t152890 : CertTree := (.conflictDup 1 3 5 7)
theorem t152890_ok : checkTreeNode 12 85 12 [3,1,11,9,10,7,5,0,0,6,2] [] [] t152890 = true := by
  decide +kernel
def t152889 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152889_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,5,0,0,6,2] [11] [] t152889 = true := by
  decide +kernel
def t152888 : CertTree := (.branch false t183035 [(3,t183036),(5,t183037),(7,t183038)])
theorem t152888_ok : checkTreeNode 12 85 12 [3,1,10,0,7,0,5,0,9,6,2] [] [] t152888 = true := by
  dsimp only [t152888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183035_ok,t183036_ok,t183037_ok,t183038_ok]
  decide +kernel
def t152887 : CertTree := (.conflictDup 4 6 8 11)
theorem t152887_ok : checkTreeNode 12 85 12 [3,1,0,0,7,11,5,9,10,6,2] [] [] t152887 = true := by
  decide +kernel
def t152886 : CertTree := (.conflictDup 3 5 8 11)
theorem t152886_ok : checkTreeNode 12 85 12 [3,1,0,11,7,0,5,9,10,6,2] [] [] t152886 = true := by
  decide +kernel
def t152885 : CertTree := (.advance 1 3 t183034)
theorem t152885_ok : checkTreeNode 12 85 12 [3,1,11,0,7,0,5,9,10,6,2] [] [] t152885 = true := by
  dsimp only [t152885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183034_ok]
  decide +kernel
def t152884 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t152884_ok : checkTreeNode 12 85 12 [3,1,0,0,7,0,5,9,10,6,2] [11] [] t152884 = true := by
  decide +kernel
def t152883 : CertTree := (.conflictDup 4 6 8 10)
theorem t152883_ok : checkTreeNode 12 85 12 [3,1,0,0,7,10,5,9,11,6,2] [] [] t152883 = true := by
  decide +kernel
def t152882 : CertTree := (.branch false t183031 [(2,t183032),(8,t183033)])
theorem t152882_ok : checkTreeNode 12 85 12 [3,1,0,11,7,10,5,9,0,6,2] [] [] t152882 = true := by
  dsimp only [t152882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183031_ok,t183032_ok,t183033_ok]
  decide +kernel
def t152881 : CertTree := (.conflictDup 0 3 5 7)
theorem t152881_ok : checkTreeNode 12 85 12 [3,1,11,0,7,10,5,9,0,6,2] [] [] t152881 = true := by
  decide +kernel
def t152880 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152880_ok : checkTreeNode 12 85 12 [3,1,0,0,7,10,5,9,0,6,2] [11] [] t152880 = true := by
  decide +kernel
def t152879 : CertTree := (.conflictDup 3 5 8 10)
theorem t152879_ok : checkTreeNode 12 85 12 [3,1,0,10,7,0,5,9,11,6,2] [] [] t152879 = true := by
  decide +kernel
def t152878 : CertTree := (.branch false t183028 [(2,t183029),(8,t183030)])
theorem t152878_ok : checkTreeNode 12 85 12 [3,1,0,10,7,11,5,9,0,6,2] [] [] t152878 = true := by
  dsimp only [t152878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183028_ok,t183029_ok,t183030_ok]
  decide +kernel
def t152877 : CertTree := (.advance 1 3 t183027)
theorem t152877_ok : checkTreeNode 12 85 12 [3,1,11,10,7,0,5,9,0,6,2] [] [] t152877 = true := by
  dsimp only [t152877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183027_ok]
  decide +kernel
def t152876 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152876_ok : checkTreeNode 12 85 12 [3,1,0,10,7,0,5,9,0,6,2] [11] [] t152876 = true := by
  decide +kernel
def t152875 : CertTree := (.conflictDup 4 7 7 9)
theorem t152875_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,5,10,11,6,2] [] [] t152875 = true := by
  decide +kernel
def t152874 : CertTree := (.branch false t183024 [(2,t183025),(8,t183026)])
theorem t152874_ok : checkTreeNode 12 85 12 [3,1,0,11,7,9,5,10,0,6,2] [] [] t152874 = true := by
  dsimp only [t152874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183024_ok,t183025_ok,t183026_ok]
  decide +kernel
def t152873 : CertTree := (.conflictDup 0 3 6 8)
theorem t152873_ok : checkTreeNode 12 85 12 [3,1,11,0,7,9,5,10,0,6,2] [] [] t152873 = true := by
  decide +kernel
def t152872 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152872_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,5,10,0,6,2] [11] [] t152872 = true := by
  decide +kernel
def t152871 : CertTree := (.conflictDup 3 5 8 10)
theorem t152871_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,5,0,11,6,2] [] [] t152871 = true := by
  decide +kernel
def t152870 : CertTree := (.conflictDup 4 6 6 8)
theorem t152870_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,5,11,0,6,2] [] [] t152870 = true := by
  decide +kernel
def t152869 : CertTree := (.conflictDup 2 4 4 7)
theorem t152869_ok : checkTreeNode 12 85 12 [3,1,11,10,7,9,5,0,0,6,2] [] [] t152869 = true := by
  decide +kernel
def t152868 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152868_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,5,0,0,6,2] [11] [] t152868 = true := by
  decide +kernel
def t152867 : CertTree := (.branch false t183021 [(2,t183022),(5,t183023)])
theorem t152867_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,5,10,11,6,2] [] [] t152867 = true := by
  dsimp only [t152867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183021_ok,t183022_ok,t183023_ok]
  decide +kernel
def t152866 : CertTree := (.conflictDup 3 5 5 7)
theorem t152866_ok : checkTreeNode 12 85 12 [3,1,0,9,7,11,5,10,0,6,2] [] [] t152866 = true := by
  decide +kernel
def t152865 : CertTree := (.conflictDup 0 3 6 8)
theorem t152865_ok : checkTreeNode 12 85 12 [3,1,11,9,7,0,5,10,0,6,2] [] [] t152865 = true := by
  decide +kernel
def t152864 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152864_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,5,10,0,6,2] [11] [] t152864 = true := by
  decide +kernel
def t152863 : CertTree := (.conflictDup 4 6 8 10)
theorem t152863_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,5,0,11,6,2] [] [] t152863 = true := by
  decide +kernel
def t152862 : CertTree := (.conflictDup 3 5 6 8)
theorem t152862_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,5,11,0,6,2] [] [] t152862 = true := by
  decide +kernel
def t152861 : CertTree := (.conflictDup 0 3 5 7)
theorem t152861_ok : checkTreeNode 12 85 12 [3,1,11,9,7,10,5,0,0,6,2] [] [] t152861 = true := by
  decide +kernel
def t152860 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152860_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,5,0,0,6,2] [11] [] t152860 = true := by
  decide +kernel
def t152859 : CertTree := (.branch false t183017 [(5,t183018),(7,t183019),(8,t183020)])
theorem t152859_ok : checkTreeNode 12 85 12 [3,1,10,9,7,0,5,0,0,6,2] [] [] t152859 = true := by
  dsimp only [t152859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183017_ok,t183018_ok,t183019_ok,t183020_ok]
  decide +kernel
def t152858 : CertTree := (.conflictDup 5 7 8 10)
theorem t152858_ok : checkTreeNode 12 85 12 [3,1,0,7,0,11,5,9,10,6,2] [] [] t152858 = true := by
  decide +kernel
def t152857 : CertTree := (.conflictDup 3 5 8 11)
theorem t152857_ok : checkTreeNode 12 85 12 [3,1,0,7,11,0,5,9,10,6,2] [] [] t152857 = true := by
  decide +kernel
def t152856 : CertTree := (.conflictDup 2 4 8 11)
theorem t152856_ok : checkTreeNode 12 85 12 [3,1,11,7,0,0,5,9,10,6,2] [] [] t152856 = true := by
  decide +kernel
def t152855 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t152855_ok : checkTreeNode 12 85 12 [3,1,0,7,0,0,5,9,10,6,2] [11] [] t152855 = true := by
  decide +kernel
def t152854 : CertTree := (.branch false t183014 [(2,t183015),(4,t183016)])
theorem t152854_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,5,9,11,6,2] [] [] t152854 = true := by
  dsimp only [t152854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183014_ok,t183015_ok,t183016_ok]
  decide +kernel
def t152853 : CertTree := (.branch false t183011 [(2,t183012),(8,t183013)])
theorem t152853_ok : checkTreeNode 12 85 12 [3,1,0,7,11,10,5,9,0,6,2] [] [] t152853 = true := by
  dsimp only [t152853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183011_ok,t183012_ok,t183013_ok]
  decide +kernel
def t152852 : CertTree := (.conflictDup 0 3 5 7)
theorem t152852_ok : checkTreeNode 12 85 12 [3,1,11,7,0,10,5,9,0,6,2] [] [] t152852 = true := by
  decide +kernel
def t152851 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152851_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,5,9,0,6,2] [11] [] t152851 = true := by
  decide +kernel
def t152850 : CertTree := (.conflictDup 3 5 8 10)
theorem t152850_ok : checkTreeNode 12 85 12 [3,1,0,7,10,0,5,9,11,6,2] [] [] t152850 = true := by
  decide +kernel
def t152849 : CertTree := (.branch false t183008 [(2,t183009),(8,t183010)])
theorem t152849_ok : checkTreeNode 12 85 12 [3,1,0,7,10,11,5,9,0,6,2] [] [] t152849 = true := by
  dsimp only [t152849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183008_ok,t183009_ok,t183010_ok]
  decide +kernel
def t152848 : CertTree := (.advance 1 3 t183007)
theorem t152848_ok : checkTreeNode 12 85 12 [3,1,11,7,10,0,5,9,0,6,2] [] [] t152848 = true := by
  dsimp only [t152848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183007_ok]
  decide +kernel
def t152847 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152847_ok : checkTreeNode 12 85 12 [3,1,0,7,10,0,5,9,0,6,2] [11] [] t152847 = true := by
  decide +kernel
def t152846 : CertTree := (.conflictDup 6 8 8 10)
theorem t152846_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,11,10,6,2] [] [] t152846 = true := by
  decide +kernel
def t152845 : CertTree := (.conflictDup 3 5 8 11)
theorem t152845_ok : checkTreeNode 12 85 12 [3,1,0,7,11,9,5,0,10,6,2] [] [] t152845 = true := by
  decide +kernel
def t152844 : CertTree := (.conflictDup 2 4 8 11)
theorem t152844_ok : checkTreeNode 12 85 12 [3,1,11,7,0,9,5,0,10,6,2] [] [] t152844 = true := by
  decide +kernel
def t152843 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152843_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,0,10,6,2] [11] [] t152843 = true := by
  decide +kernel
def t152842 : CertTree := (.branch false t183004 [(2,t183005),(4,t183006)])
theorem t152842_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,10,11,6,2] [] [] t152842 = true := by
  dsimp only [t152842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183004_ok,t183005_ok,t183006_ok]
  decide +kernel
def t152841 : CertTree := (.branch false t183001 [(2,t183002),(8,t183003)])
theorem t152841_ok : checkTreeNode 12 85 12 [3,1,0,7,11,9,5,10,0,6,2] [] [] t152841 = true := by
  dsimp only [t152841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183001_ok,t183002_ok,t183003_ok]
  decide +kernel
def t152840 : CertTree := (.conflictDup 0 3 6 8)
theorem t152840_ok : checkTreeNode 12 85 12 [3,1,11,7,0,9,5,10,0,6,2] [] [] t152840 = true := by
  decide +kernel
def t152839 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152839_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,10,0,6,2] [11] [] t152839 = true := by
  decide +kernel
def t152838 : CertTree := (.conflictDup 4 6 8 11)
theorem t152838_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,5,0,11,6,2] [] [] t152838 = true := by
  decide +kernel
def t152837 : CertTree := (.branch false t182998 [(2,t182999),(8,t183000)])
theorem t152837_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,5,11,0,6,2] [] [] t152837 = true := by
  dsimp only [t152837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182998_ok,t182999_ok,t183000_ok]
  decide +kernel
def t152836 : CertTree := (.conflictDup 1 4 4 6)
theorem t152836_ok : checkTreeNode 12 85 12 [3,1,11,7,10,9,5,0,0,6,2] [] [] t152836 = true := by
  decide +kernel
def t152835 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152835_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,5,0,0,6,2] [11] [] t152835 = true := by
  decide +kernel
def t152834 : CertTree := (.branch false t182995 [(2,t182996),(5,t182997)])
theorem t152834_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,5,10,11,6,2] [] [] t152834 = true := by
  dsimp only [t152834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182995_ok,t182996_ok,t182997_ok]
  decide +kernel
def t152833 : CertTree := (.conflictDup 3 5 5 7)
theorem t152833_ok : checkTreeNode 12 85 12 [3,1,0,7,9,11,5,10,0,6,2] [] [] t152833 = true := by
  decide +kernel
def t152832 : CertTree := (.conflictDup 0 3 6 8)
theorem t152832_ok : checkTreeNode 12 85 12 [3,1,11,7,9,0,5,10,0,6,2] [] [] t152832 = true := by
  decide +kernel
def t152831 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152831_ok : checkTreeNode 12 85 12 [3,1,0,7,9,0,5,10,0,6,2] [11] [] t152831 = true := by
  decide +kernel
def t152830 : CertTree := (.conflictDup 4 6 8 11)
theorem t152830_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,5,0,11,6,2] [] [] t152830 = true := by
  decide +kernel
def t152829 : CertTree := (.conflictDup 3 5 6 8)
theorem t152829_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,5,11,0,6,2] [] [] t152829 = true := by
  decide +kernel
def t152828 : CertTree := (.conflictDup 0 3 5 7)
theorem t152828_ok : checkTreeNode 12 85 12 [3,1,11,7,9,10,5,0,0,6,2] [] [] t152828 = true := by
  decide +kernel
def t152827 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152827_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,5,0,0,6,2] [11] [] t152827 = true := by
  decide +kernel
def t113283 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t113283_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,5,7,10,6,2] [] [] t113283 = true := by
  decide +kernel
def t113282 : CertTree := (.branch false t152941 [(2,t152942),(3,t152943),(8,t152944)])
theorem t113282_ok : checkTreeNode 12 85 11 [3,1,0,0,10,9,5,7,0,6,2] [] [] t113282 = true := by
  dsimp only [t113282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152941_ok,t152942_ok,t152943_ok,t152944_ok]
  decide +kernel
def t113281 : CertTree := (.branch false t152937 [(2,t152938),(4,t152939),(8,t152940)])
theorem t113281_ok : checkTreeNode 12 85 11 [3,1,0,10,0,9,5,7,0,6,2] [] [] t113281 = true := by
  dsimp only [t113281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152937_ok,t152938_ok,t152939_ok,t152940_ok]
  decide +kernel
def t113280 : CertTree := (.conflictDup 0 3 5 7)
theorem t113280_ok : checkTreeNode 12 85 11 [3,1,10,0,0,9,5,7,0,6,2] [] [] t113280 = true := by
  decide +kernel
def t113279 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113279_ok : checkTreeNode 12 85 11 [3,1,0,0,0,9,5,7,0,6,2] [10] [] t113279 = true := by
  decide +kernel
def t113278 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t113278_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,5,7,10,6,2] [] [] t113278 = true := by
  decide +kernel
def t113277 : CertTree := (.branch false t152933 [(2,t152934),(3,t152935),(8,t152936)])
theorem t113277_ok : checkTreeNode 12 85 11 [3,1,0,0,9,10,5,7,0,6,2] [] [] t113277 = true := by
  dsimp only [t113277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152933_ok,t152934_ok,t152935_ok,t152936_ok]
  decide +kernel
def t113276 : CertTree := (.branch false t152929 [(2,t152930),(5,t152931),(8,t152932)])
theorem t113276_ok : checkTreeNode 12 85 11 [3,1,0,10,9,0,5,7,0,6,2] [] [] t113276 = true := by
  dsimp only [t113276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152929_ok,t152930_ok,t152931_ok,t152932_ok]
  decide +kernel
def t113275 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t113275_ok : checkTreeNode 12 85 11 [3,1,10,0,9,0,5,7,0,6,2] [] [] t113275 = true := by
  decide +kernel
def t113274 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113274_ok : checkTreeNode 12 85 11 [3,1,0,0,9,0,5,7,0,6,2] [10] [] t113274 = true := by
  decide +kernel
def t113273 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t113273_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,5,7,10,6,2] [] [] t113273 = true := by
  decide +kernel
def t113272 : CertTree := (.branch false t152925 [(2,t152926),(4,t152927),(8,t152928)])
theorem t113272_ok : checkTreeNode 12 85 11 [3,1,0,9,0,10,5,7,0,6,2] [] [] t113272 = true := by
  dsimp only [t113272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152925_ok,t152926_ok,t152927_ok,t152928_ok]
  decide +kernel
def t113271 : CertTree := (.branch false t152921 [(2,t152922),(5,t152923),(8,t152924)])
theorem t113271_ok : checkTreeNode 12 85 11 [3,1,0,9,10,0,5,7,0,6,2] [] [] t113271 = true := by
  dsimp only [t113271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152921_ok,t152922_ok,t152923_ok,t152924_ok]
  decide +kernel
def t113270 : CertTree := (.dual 5 [(1,p 0x5ca4a07962948),(3,p 0x1a294a)] [])
theorem t113270_ok : checkTreeNode 12 85 11 [3,1,10,9,0,0,5,7,0,6,2] [] [] t113270 = true := by
  decide +kernel
def t113269 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113269_ok : checkTreeNode 12 85 11 [3,1,0,9,0,0,5,7,0,6,2] [10] [] t113269 = true := by
  decide +kernel
def t113268 : CertTree := (.conflictDup 6 8 8 10)
theorem t113268_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,5,10,9,6,2] [] [] t113268 = true := by
  decide +kernel
def t113267 : CertTree := (.conflictDup 4 6 8 11)
theorem t113267_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,5,0,9,6,2] [] [] t113267 = true := by
  decide +kernel
def t113266 : CertTree := (.branch false t152917 [(2,t152918),(4,t152919),(7,t152920)])
theorem t113266_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,5,0,9,6,2] [] [] t113266 = true := by
  dsimp only [t113266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152917_ok,t152918_ok,t152919_ok,t152920_ok]
  decide +kernel
def t113265 : CertTree := (.dual 2 [(1,p 0x44841c6922106)] [])
theorem t113265_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,5,0,9,6,2] [] [] t113265 = true := by
  decide +kernel
def t113264 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t113264_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,5,0,9,6,2] [10] [] t113264 = true := by
  decide +kernel
def t113263 : CertTree := (.dual 10000 [(667,p 0x44f24418820c2),(666,p 0x3cd24418820c2),(667,p 0x34b1c318818c2)] [])
theorem t113263_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,5,9,10,6,2] [] [] t113263 = true := by
  decide +kernel
def t113262 : CertTree := (.branch false t152913 [(2,t152914),(3,t152915),(8,t152916)])
theorem t113262_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,5,9,0,6,2] [] [] t113262 = true := by
  dsimp only [t113262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152913_ok,t152914_ok,t152915_ok,t152916_ok]
  decide +kernel
def t113261 : CertTree := (.branch false t152909 [(2,t152910),(4,t152911),(8,t152912)])
theorem t113261_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,5,9,0,6,2] [] [] t113261 = true := by
  dsimp only [t113261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152909_ok,t152910_ok,t152911_ok,t152912_ok]
  decide +kernel
def t113260 : CertTree := (.conflictDup 0 3 6 8)
theorem t113260_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,5,9,0,6,2] [] [] t113260 = true := by
  decide +kernel
def t113259 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113259_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,5,9,0,6,2] [10] [] t113259 = true := by
  decide +kernel
def t113258 : CertTree := (.conflictDup 4 6 8 10)
theorem t113258_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,0,10,6,2] [] [] t113258 = true := by
  decide +kernel
def t113257 : CertTree := (.branch false t152905 [(2,t152906),(3,t152907),(8,t152908)])
theorem t113257_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,10,0,6,2] [] [] t113257 = true := by
  dsimp only [t113257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152905_ok,t152906_ok,t152907_ok,t152908_ok]
  decide +kernel
def t113256 : CertTree := (.branch false t152901 [(2,t152902),(7,t152903),(8,t152904)])
theorem t113256_ok : checkTreeNode 12 85 11 [3,1,0,10,9,7,5,0,0,6,2] [] [] t113256 = true := by
  dsimp only [t113256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152901_ok,t152902_ok,t152903_ok,t152904_ok]
  decide +kernel
def t113255 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t113255_ok : checkTreeNode 12 85 11 [3,1,10,0,9,7,5,0,0,6,2] [] [] t113255 = true := by
  decide +kernel
def t113254 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113254_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,0,0,6,2] [10] [] t113254 = true := by
  decide +kernel
def t113253 : CertTree := (.branch false t152897 [(2,t152898),(4,t152899),(7,t152900)])
theorem t113253_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,0,10,6,2] [] [] t113253 = true := by
  dsimp only [t113253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152897_ok,t152898_ok,t152899_ok,t152900_ok]
  decide +kernel
def t113252 : CertTree := (.branch false t152893 [(2,t152894),(4,t152895),(8,t152896)])
theorem t113252_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,10,0,6,2] [] [] t113252 = true := by
  dsimp only [t113252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152893_ok,t152894_ok,t152895_ok,t152896_ok]
  decide +kernel
def t113251 : CertTree := (.branch false t152889 [(2,t152890),(7,t152891),(8,t152892)])
theorem t113251_ok : checkTreeNode 12 85 11 [3,1,0,9,10,7,5,0,0,6,2] [] [] t113251 = true := by
  dsimp only [t113251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152889_ok,t152890_ok,t152891_ok,t152892_ok]
  decide +kernel
def t113250 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t113250_ok : checkTreeNode 12 85 11 [3,1,10,9,0,7,5,0,0,6,2] [] [] t113250 = true := by
  decide +kernel
def t113249 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113249_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,0,0,6,2] [10] [] t113249 = true := by
  decide +kernel
def t113248 : CertTree := (.conflictDup 6 8 8 10)
theorem t113248_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,10,9,6,2] [] [] t113248 = true := by
  decide +kernel
def t113247 : CertTree := (.conflictDup 4 6 8 11)
theorem t113247_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,5,0,9,6,2] [] [] t113247 = true := by
  decide +kernel
def t113246 : CertTree := (.conflictDup 3 5 8 11)
theorem t113246_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,5,0,9,6,2] [] [] t113246 = true := by
  decide +kernel
def t113245 : CertTree := (.advance 1 3 t152888)
theorem t113245_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,5,0,9,6,2] [] [] t113245 = true := by
  dsimp only [t113245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152888_ok]
  decide +kernel
def t113244 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t113244_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,0,9,6,2] [10] [] t113244 = true := by
  decide +kernel
def t113243 : CertTree := (.branch false t152884 [(2,t152885),(3,t152886),(5,t152887)])
theorem t113243_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,9,10,6,2] [] [] t113243 = true := by
  dsimp only [t113243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152884_ok,t152885_ok,t152886_ok,t152887_ok]
  decide +kernel
def t113242 : CertTree := (.branch false t152880 [(2,t152881),(3,t152882),(8,t152883)])
theorem t113242_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,5,9,0,6,2] [] [] t113242 = true := by
  dsimp only [t113242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152880_ok,t152881_ok,t152882_ok,t152883_ok]
  decide +kernel
def t113241 : CertTree := (.branch false t152876 [(2,t152877),(5,t152878),(8,t152879)])
theorem t113241_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,5,9,0,6,2] [] [] t113241 = true := by
  dsimp only [t113241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152876_ok,t152877_ok,t152878_ok,t152879_ok]
  decide +kernel
def t113240 : CertTree := (.conflictDup 0 3 6 8)
theorem t113240_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,5,9,0,6,2] [] [] t113240 = true := by
  decide +kernel
def t113239 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t113239_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,9,0,6,2] [10] [] t113239 = true := by
  decide +kernel
def t113238 : CertTree := (.conflictDup 4 6 8 10)
theorem t113238_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,0,10,6,2] [] [] t113238 = true := by
  decide +kernel
def t113237 : CertTree := (.branch false t152872 [(2,t152873),(3,t152874),(8,t152875)])
theorem t113237_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,10,0,6,2] [] [] t113237 = true := by
  dsimp only [t113237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152872_ok,t152873_ok,t152874_ok,t152875_ok]
  decide +kernel
def t113236 : CertTree := (.branch false t152868 [(2,t152869),(7,t152870),(8,t152871)])
theorem t113236_ok : checkTreeNode 12 85 11 [3,1,0,10,7,9,5,0,0,6,2] [] [] t113236 = true := by
  dsimp only [t113236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152868_ok,t152869_ok,t152870_ok,t152871_ok]
  decide +kernel
def t113235 : CertTree := (.conflictDup 0 3 5 7)
theorem t113235_ok : checkTreeNode 12 85 11 [3,1,10,0,7,9,5,0,0,6,2] [] [] t113235 = true := by
  decide +kernel
def t113234 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t113234_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,0,0,6,2] [10] [] t113234 = true := by
  decide +kernel
def t113233 : CertTree := (.conflictDup 3 5 8 10)
theorem t113233_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,0,10,6,2] [] [] t113233 = true := by
  decide +kernel
def t113232 : CertTree := (.branch false t152864 [(2,t152865),(5,t152866),(8,t152867)])
theorem t113232_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,10,0,6,2] [] [] t113232 = true := by
  dsimp only [t113232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152864_ok,t152865_ok,t152866_ok,t152867_ok]
  decide +kernel
def t113231 : CertTree := (.branch false t152860 [(2,t152861),(7,t152862),(8,t152863)])
theorem t113231_ok : checkTreeNode 12 85 11 [3,1,0,9,7,10,5,0,0,6,2] [] [] t113231 = true := by
  dsimp only [t113231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152860_ok,t152861_ok,t152862_ok,t152863_ok]
  decide +kernel
def t113230 : CertTree := (.advance 1 3 t152859)
theorem t113230_ok : checkTreeNode 12 85 11 [3,1,10,9,7,0,5,0,0,6,2] [] [] t113230 = true := by
  dsimp only [t113230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152859_ok]
  decide +kernel
def t113229 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113229_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,0,0,6,2] [10] [] t113229 = true := by
  decide +kernel
def t113228 : CertTree := (.conflictDup 6 8 8 10)
theorem t113228_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,10,9,6,2] [] [] t113228 = true := by
  decide +kernel
def t113227 : CertTree := (.conflictDup 5 7 8 10)
theorem t113227_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,5,0,9,6,2] [] [] t113227 = true := by
  decide +kernel
def t113226 : CertTree := (.conflictDup 3 5 8 11)
theorem t113226_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,5,0,9,6,2] [] [] t113226 = true := by
  decide +kernel
def t113225 : CertTree := (.conflictDup 2 4 8 11)
theorem t113225_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,5,0,9,6,2] [] [] t113225 = true := by
  decide +kernel
def t113224 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113224_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,0,9,6,2] [10] [] t113224 = true := by
  decide +kernel
def t113223 : CertTree := (.branch false t152855 [(2,t152856),(4,t152857),(5,t152858)])
theorem t113223_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,9,10,6,2] [] [] t113223 = true := by
  dsimp only [t113223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152855_ok,t152856_ok,t152857_ok,t152858_ok]
  decide +kernel
def t113222 : CertTree := (.branch false t152851 [(2,t152852),(4,t152853),(8,t152854)])
theorem t113222_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,5,9,0,6,2] [] [] t113222 = true := by
  dsimp only [t113222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152851_ok,t152852_ok,t152853_ok,t152854_ok]
  decide +kernel
def t113221 : CertTree := (.branch false t152847 [(2,t152848),(5,t152849),(8,t152850)])
theorem t113221_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,5,9,0,6,2] [] [] t113221 = true := by
  dsimp only [t113221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152847_ok,t152848_ok,t152849_ok,t152850_ok]
  decide +kernel
def t113220 : CertTree := (.conflictDup 0 3 6 8)
theorem t113220_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,5,9,0,6,2] [] [] t113220 = true := by
  decide +kernel
def t113219 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t113219_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,9,0,6,2] [10] [] t113219 = true := by
  decide +kernel
def t113218 : CertTree := (.branch false t152843 [(2,t152844),(4,t152845),(7,t152846)])
theorem t113218_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,0,10,6,2] [] [] t113218 = true := by
  dsimp only [t113218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152843_ok,t152844_ok,t152845_ok,t152846_ok]
  decide +kernel
def t113217 : CertTree := (.branch false t152839 [(2,t152840),(4,t152841),(8,t152842)])
theorem t113217_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,10,0,6,2] [] [] t113217 = true := by
  dsimp only [t113217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152839_ok,t152840_ok,t152841_ok,t152842_ok]
  decide +kernel
def t113216 : CertTree := (.branch false t152835 [(2,t152836),(7,t152837),(8,t152838)])
theorem t113216_ok : checkTreeNode 12 85 11 [3,1,0,7,10,9,5,0,0,6,2] [] [] t113216 = true := by
  dsimp only [t113216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152835_ok,t152836_ok,t152837_ok,t152838_ok]
  decide +kernel
def t113215 : CertTree := (.conflictDup 0 3 5 7)
theorem t113215_ok : checkTreeNode 12 85 11 [3,1,10,7,0,9,5,0,0,6,2] [] [] t113215 = true := by
  decide +kernel
def t113214 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113214_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,0,0,6,2] [10] [] t113214 = true := by
  decide +kernel
def t113213 : CertTree := (.conflictDup 3 5 8 10)
theorem t113213_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,0,10,6,2] [] [] t113213 = true := by
  decide +kernel
def t113212 : CertTree := (.branch false t152831 [(2,t152832),(5,t152833),(8,t152834)])
theorem t113212_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,10,0,6,2] [] [] t113212 = true := by
  dsimp only [t113212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152831_ok,t152832_ok,t152833_ok,t152834_ok]
  decide +kernel
def t113211 : CertTree := (.branch false t152827 [(2,t152828),(7,t152829),(8,t152830)])
theorem t113211_ok : checkTreeNode 12 85 11 [3,1,0,7,9,10,5,0,0,6,2] [] [] t113211 = true := by
  dsimp only [t113211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152827_ok,t152828_ok,t152829_ok,t152830_ok]
  decide +kernel
def t113210 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t113210_ok : checkTreeNode 12 85 11 [3,1,10,7,9,0,5,0,0,6,2] [] [] t113210 = true := by
  decide +kernel
def t113209 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113209_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,0,0,6,2] [10] [] t113209 = true := by
  decide +kernel
def t74512 : CertTree := (.dual 6 [(1,p 0x113cd24418820c2)] [])
theorem t74512_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,5,7,9,6,2] [] [] t74512 = true := by
  decide +kernel
def t74511 : CertTree := (.branch false t113279 [(2,t113280),(3,t113281),(4,t113282),(8,t113283)])
theorem t74511_ok : checkTreeNode 12 85 10 [3,1,0,0,0,9,5,7,0,6,2] [] [] t74511 = true := by
  dsimp only [t74511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113279_ok,t113280_ok,t113281_ok,t113282_ok,t113283_ok]
  decide +kernel
def t74510 : CertTree := (.branch false t113274 [(2,t113275),(3,t113276),(5,t113277),(8,t113278)])
theorem t74510_ok : checkTreeNode 12 85 10 [3,1,0,0,9,0,5,7,0,6,2] [] [] t74510 = true := by
  dsimp only [t74510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113274_ok,t113275_ok,t113276_ok,t113277_ok,t113278_ok]
  decide +kernel
def t74509 : CertTree := (.branch false t113269 [(2,t113270),(4,t113271),(5,t113272),(8,t113273)])
theorem t74509_ok : checkTreeNode 12 85 10 [3,1,0,9,0,0,5,7,0,6,2] [] [] t74509 = true := by
  dsimp only [t74509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113269_ok,t113270_ok,t113271_ok,t113272_ok,t113273_ok]
  decide +kernel
def t74508 : CertTree := (.dual 2 [(1,p 0xa4a46962108),(1,p 0x6962108)] [])
theorem t74508_ok : checkTreeNode 12 85 10 [3,1,9,0,0,0,5,7,0,6,2] [] [] t74508 = true := by
  decide +kernel
def t74507 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t74507_ok : checkTreeNode 12 85 10 [3,1,0,0,0,0,5,7,0,6,2] [9] [] t74507 = true := by
  decide +kernel
def t74506 : CertTree := (.branch false t113264 [(2,t113265),(3,t113266),(4,t113267),(7,t113268)])
theorem t74506_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,0,9,6,2] [] [] t74506 = true := by
  dsimp only [t74506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113264_ok,t113265_ok,t113266_ok,t113267_ok,t113268_ok]
  decide +kernel
def t74505 : CertTree := (.branch false t113259 [(2,t113260),(3,t113261),(4,t113262),(8,t113263)])
theorem t74505_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,9,0,6,2] [] [] t74505 = true := by
  dsimp only [t74505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113259_ok,t113260_ok,t113261_ok,t113262_ok,t113263_ok]
  decide +kernel
def t74504 : CertTree := (.branch false t113254 [(2,t113255),(3,t113256),(7,t113257),(8,t113258)])
theorem t74504_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,5,0,0,6,2] [] [] t74504 = true := by
  dsimp only [t74504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113254_ok,t113255_ok,t113256_ok,t113257_ok,t113258_ok]
  decide +kernel
def t74503 : CertTree := (.branch false t113249 [(2,t113250),(4,t113251),(7,t113252),(8,t113253)])
theorem t74503_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,5,0,0,6,2] [] [] t74503 = true := by
  dsimp only [t74503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113249_ok,t113250_ok,t113251_ok,t113252_ok,t113253_ok]
  decide +kernel
def t74502 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t74502_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,5,0,0,6,2] [] [] t74502 = true := by
  decide +kernel
def t74501 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t74501_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,0,0,6,2] [9] [] t74501 = true := by
  decide +kernel
def t74500 : CertTree := (.branch false t113244 [(2,t113245),(3,t113246),(5,t113247),(7,t113248)])
theorem t74500_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,0,9,6,2] [] [] t74500 = true := by
  dsimp only [t74500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113244_ok,t113245_ok,t113246_ok,t113247_ok,t113248_ok]
  decide +kernel
def t74499 : CertTree := (.branch false t113239 [(2,t113240),(3,t113241),(5,t113242),(8,t113243)])
theorem t74499_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,9,0,6,2] [] [] t74499 = true := by
  dsimp only [t74499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113239_ok,t113240_ok,t113241_ok,t113242_ok,t113243_ok]
  decide +kernel
def t74498 : CertTree := (.branch false t113234 [(2,t113235),(3,t113236),(7,t113237),(8,t113238)])
theorem t74498_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,5,0,0,6,2] [] [] t74498 = true := by
  dsimp only [t74498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113234_ok,t113235_ok,t113236_ok,t113237_ok,t113238_ok]
  decide +kernel
def t74497 : CertTree := (.branch false t113229 [(2,t113230),(5,t113231),(7,t113232),(8,t113233)])
theorem t74497_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,5,0,0,6,2] [] [] t74497 = true := by
  dsimp only [t74497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113229_ok,t113230_ok,t113231_ok,t113232_ok,t113233_ok]
  decide +kernel
def t74496 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t74496_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,5,0,0,6,2] [] [] t74496 = true := by
  decide +kernel
def t74495 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t74495_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,0,0,6,2] [9] [] t74495 = true := by
  decide +kernel
def t74494 : CertTree := (.branch false t113224 [(2,t113225),(4,t113226),(5,t113227),(7,t113228)])
theorem t74494_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,0,9,6,2] [] [] t74494 = true := by
  dsimp only [t74494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113224_ok,t113225_ok,t113226_ok,t113227_ok,t113228_ok]
  decide +kernel
def t74493 : CertTree := (.branch false t113219 [(2,t113220),(4,t113221),(5,t113222),(8,t113223)])
theorem t74493_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,9,0,6,2] [] [] t74493 = true := by
  dsimp only [t74493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113219_ok,t113220_ok,t113221_ok,t113222_ok,t113223_ok]
  decide +kernel
def t74492 : CertTree := (.branch false t113214 [(2,t113215),(4,t113216),(7,t113217),(8,t113218)])
theorem t74492_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,5,0,0,6,2] [] [] t74492 = true := by
  dsimp only [t74492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113214_ok,t113215_ok,t113216_ok,t113217_ok,t113218_ok]
  decide +kernel
def t74491 : CertTree := (.branch false t113209 [(2,t113210),(5,t113211),(7,t113212),(8,t113213)])
theorem t74491_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,5,0,0,6,2] [] [] t74491 = true := by
  dsimp only [t74491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113209_ok,t113210_ok,t113211_ok,t113212_ok,t113213_ok]
  decide +kernel
def t74490 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t74490_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,5,0,0,6,2] [] [] t74490 = true := by
  decide +kernel
def t74489 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t74489_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,0,0,6,2] [9] [] t74489 = true := by
  decide +kernel
def t40100 : CertTree := (.branch false t74507 [(2,t74508),(3,t74509),(4,t74510),(5,t74511),(8,t74512)])
theorem t40100_ok : checkTreeNode 12 85 9 [3,1,0,0,0,0,5,7,0,6,2] [] [] t40100 = true := by
  dsimp only [t40100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74507_ok,t74508_ok,t74509_ok,t74510_ok,t74511_ok,t74512_ok]
  decide +kernel
def t40099 : CertTree := (.branch false t74501 [(2,t74502),(3,t74503),(4,t74504),(7,t74505),(8,t74506)])
theorem t40099_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,0,0,6,2] [] [] t40099 = true := by
  dsimp only [t40099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74501_ok,t74502_ok,t74503_ok,t74504_ok,t74505_ok,t74506_ok]
  decide +kernel
def t40098 : CertTree := (.branch false t74495 [(2,t74496),(3,t74497),(5,t74498),(7,t74499),(8,t74500)])
theorem t40098_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,0,0,6,2] [] [] t40098 = true := by
  dsimp only [t40098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74495_ok,t74496_ok,t74497_ok,t74498_ok,t74499_ok,t74500_ok]
  decide +kernel
def t40097 : CertTree := (.branch false t74489 [(2,t74490),(4,t74491),(5,t74492),(7,t74493),(8,t74494)])
theorem t40097_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,0,0,6,2] [] [] t40097 = true := by
  dsimp only [t40097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74489_ok,t74490_ok,t74491_ok,t74492_ok,t74493_ok,t74494_ok]
  decide +kernel
def t19775 : CertTree := (.advance 9 11 t40100)
theorem t19775_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,7,0,6,2] [] [] t19775 = true := by
  dsimp only [t19775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40100_ok]
  decide +kernel
def t19774 : CertTree := (.advance 9 11 t40099)
theorem t19774_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,5,0,0,6,2] [] [] t19774 = true := by
  dsimp only [t19774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40099_ok]
  decide +kernel
def t19773 : CertTree := (.advance 9 11 t40098)
theorem t19773_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,5,0,0,6,2] [] [] t19773 = true := by
  dsimp only [t19773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40098_ok]
  decide +kernel
def t19772 : CertTree := (.advance 9 11 t40097)
theorem t19772_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,5,0,0,6,2] [] [] t19772 = true := by
  dsimp only [t19772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40097_ok]
  decide +kernel
end Pure12L85
