import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209973 : CertTree := (.conflictDup 3 6 7 9)
theorem t209973_ok : checkTreeNode 12 85 16 [4,1,0,10,2,11,7,15,8,6,3] [] [] t209973 = true := by
  decide +kernel
def t209972 : CertTree := (.conflictDup 0 3 4 7)
theorem t209972_ok : checkTreeNode 12 85 16 [4,1,15,10,2,11,7,0,8,6,3] [] [] t209972 = true := by
  decide +kernel
def t209971 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209971_ok : checkTreeNode 12 85 16 [4,1,0,10,2,11,7,0,8,6,3] [15] [] t209971 = true := by
  decide +kernel
def t209970 : CertTree := (.conflictDup 3 7 7 11)
theorem t209970_ok : checkTreeNode 12 85 16 [4,1,0,9,2,12,8,15,6,7,3] [] [] t209970 = true := by
  decide +kernel
def t209969 : CertTree := (.conflictDup 1 3 8 11)
theorem t209969_ok : checkTreeNode 12 85 16 [4,1,15,9,2,12,8,0,6,7,3] [] [] t209969 = true := by
  decide +kernel
def t209968 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209968_ok : checkTreeNode 12 85 16 [4,1,0,9,2,12,8,0,6,7,3] [15] [] t209968 = true := by
  decide +kernel
def t207125 : CertTree := (.conflictDup 4 7 7 9)
theorem t207125_ok : checkTreeNode 12 85 15 [4,1,12,0,2,8,11,7,14,6,3] [] [] t207125 = true := by
  decide +kernel
def t207124 : CertTree := (.conflictDup 2 4 5 8)
theorem t207124_ok : checkTreeNode 12 85 15 [4,1,12,14,2,8,11,7,0,6,3] [] [] t207124 = true := by
  decide +kernel
def t207123 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207123_ok : checkTreeNode 12 85 15 [4,1,12,0,2,8,11,7,0,6,3] [14] [] t207123 = true := by
  decide +kernel
def t207122 : CertTree := (.branch false t209971 [(2,t209972),(7,t209973)])
theorem t207122_ok : checkTreeNode 12 85 15 [4,1,0,10,2,11,7,0,8,6,3] [] [] t207122 = true := by
  dsimp only [t207122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209971_ok,t209972_ok,t209973_ok]
  decide +kernel
def t207121 : CertTree := (.branch false t209968 [(2,t209969),(7,t209970)])
theorem t207121_ok : checkTreeNode 12 85 15 [4,1,0,9,2,12,8,0,6,7,3] [] [] t207121 = true := by
  dsimp only [t207121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209968_ok,t209969_ok,t209970_ok]
  decide +kernel
def t207120 : CertTree := (.conflictDup 5 7 8 11)
theorem t207120_ok : checkTreeNode 12 85 15 [4,1,12,0,2,7,14,6,10,8,3] [] [] t207120 = true := by
  decide +kernel
def t207119 : CertTree := (.conflictDup 1 4 7 11)
theorem t207119_ok : checkTreeNode 12 85 15 [4,1,12,14,2,7,0,6,10,8,3] [] [] t207119 = true := by
  decide +kernel
def t207118 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207118_ok : checkTreeNode 12 85 15 [4,1,12,0,2,7,0,6,10,8,3] [14] [] t207118 = true := by
  decide +kernel
def t199083 : CertTree := (.conflictDup 6 8 8 11)
theorem t199083_ok : checkTreeNode 12 85 14 [4,1,0,12,2,8,13,7,11,6,3] [] [] t199083 = true := by
  decide +kernel
def t199082 : CertTree := (.conflictDup 2 5 7 11)
theorem t199082_ok : checkTreeNode 12 85 14 [4,1,13,12,2,8,0,7,11,6,3] [] [] t199082 = true := by
  decide +kernel
def t199081 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199081_ok : checkTreeNode 12 85 14 [4,1,0,12,2,8,0,7,11,6,3] [13] [] t199081 = true := by
  decide +kernel
def t199080 : CertTree := (.branch false t207123 [(3,t207124),(8,t207125)])
theorem t199080_ok : checkTreeNode 12 85 14 [4,1,12,0,2,8,11,7,0,6,3] [] [] t199080 = true := by
  dsimp only [t199080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207123_ok,t207124_ok,t207125_ok]
  decide +kernel
def t199079 : CertTree := (.advance 8 10 t207122)
theorem t199079_ok : checkTreeNode 12 85 14 [4,1,0,10,2,11,7,0,8,6,3] [] [] t199079 = true := by
  dsimp only [t199079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207122_ok]
  decide +kernel
def t199078 : CertTree := (.advance 4 6 t207121)
theorem t199078_ok : checkTreeNode 12 85 14 [4,1,0,9,2,12,8,0,6,7,3] [] [] t199078 = true := by
  dsimp only [t199078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207121_ok]
  decide +kernel
def t199077 : CertTree := (.branch false t207118 [(3,t207119),(6,t207120)])
theorem t199077_ok : checkTreeNode 12 85 14 [4,1,12,0,2,7,0,6,10,8,3] [] [] t199077 = true := by
  dsimp only [t199077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207118_ok,t207119_ok,t207120_ok]
  decide +kernel
def t181047 : CertTree := (.conflictDup 5 7 8 11)
theorem t181047_ok : checkTreeNode 12 85 13 [4,1,0,0,2,8,12,7,11,6,3] [] [] t181047 = true := by
  decide +kernel
def t181046 : CertTree := (.branch false t199081 [(2,t199082),(6,t199083)])
theorem t181046_ok : checkTreeNode 12 85 13 [4,1,0,12,2,8,0,7,11,6,3] [] [] t181046 = true := by
  dsimp only [t181046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199081_ok,t199082_ok,t199083_ok]
  decide +kernel
def t181045 : CertTree := (.conflictDup 0 3 8 10)
theorem t181045_ok : checkTreeNode 12 85 13 [4,1,12,0,2,8,0,7,11,6,3] [] [] t181045 = true := by
  decide +kernel
def t181044 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181044_ok : checkTreeNode 12 85 13 [4,1,0,0,2,8,0,7,11,6,3] [12] [] t181044 = true := by
  decide +kernel
def t181043 : CertTree := (.conflictDup 4 7 8 11)
theorem t181043_ok : checkTreeNode 12 85 13 [4,1,0,0,2,8,11,7,12,6,3] [] [] t181043 = true := by
  decide +kernel
def t181042 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t181042_ok : checkTreeNode 12 85 13 [4,1,0,12,2,8,11,7,0,6,3] [] [] t181042 = true := by
  decide +kernel
def t181041 : CertTree := (.advance 1 3 t199080)
theorem t181041_ok : checkTreeNode 12 85 13 [4,1,12,0,2,8,11,7,0,6,3] [] [] t181041 = true := by
  dsimp only [t181041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199080_ok]
  decide +kernel
def t181040 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t181040_ok : checkTreeNode 12 85 13 [4,1,0,0,2,8,11,7,0,6,3] [12] [] t181040 = true := by
  decide +kernel
def t181039 : CertTree := (.conflictDup 3 6 8 11)
theorem t181039_ok : checkTreeNode 12 85 13 [4,1,0,11,2,8,0,7,12,6,3] [] [] t181039 = true := by
  decide +kernel
def t181038 : CertTree := (.dual 9997 [(833,p 0x172d281693894984a4a34618830c2),(834,p 0x4a52)] [])
theorem t181038_ok : checkTreeNode 12 85 13 [4,1,0,11,2,8,12,7,0,6,3] [] [] t181038 = true := by
  decide +kernel
def t181037 : CertTree := (.conflictDup 1 3 3 5)
theorem t181037_ok : checkTreeNode 12 85 13 [4,1,12,11,2,8,0,7,0,6,3] [] [] t181037 = true := by
  decide +kernel
def t181036 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t181036_ok : checkTreeNode 12 85 13 [4,1,0,11,2,8,0,7,0,6,3] [12] [] t181036 = true := by
  decide +kernel
def t181035 : CertTree := (.advance 4 6 t199079)
theorem t181035_ok : checkTreeNode 12 85 13 [4,1,0,10,2,11,7,0,8,6,3] [] [] t181035 = true := by
  dsimp only [t181035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199079_ok]
  decide +kernel
def t181034 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t181034_ok : checkTreeNode 12 85 13 [4,1,0,9,2,0,8,12,6,7,3] [] [] t181034 = true := by
  decide +kernel
def t181033 : CertTree := (.advance 8 10 t199078)
theorem t181033_ok : checkTreeNode 12 85 13 [4,1,0,9,2,12,8,0,6,7,3] [] [] t181033 = true := by
  dsimp only [t181033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199078_ok]
  decide +kernel
def t181032 : CertTree := (.conflictDup 1 3 8 10)
theorem t181032_ok : checkTreeNode 12 85 13 [4,1,12,9,2,0,8,0,6,7,3] [] [] t181032 = true := by
  decide +kernel
def t181031 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t181031_ok : checkTreeNode 12 85 13 [4,1,0,9,2,0,8,0,6,7,3] [12] [] t181031 = true := by
  decide +kernel
def t181030 : CertTree := (.conflictDup 4 7 8 11)
theorem t181030_ok : checkTreeNode 12 85 13 [4,1,0,0,2,7,12,6,10,8,3] [] [] t181030 = true := by
  decide +kernel
def t181029 : CertTree := (.conflictDup 3 6 8 11)
theorem t181029_ok : checkTreeNode 12 85 13 [4,1,0,12,2,7,0,6,10,8,3] [] [] t181029 = true := by
  decide +kernel
def t181028 : CertTree := (.advance 1 3 t199077)
theorem t181028_ok : checkTreeNode 12 85 13 [4,1,12,0,2,7,0,6,10,8,3] [] [] t181028 = true := by
  dsimp only [t181028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199077_ok]
  decide +kernel
def t181027 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t181027_ok : checkTreeNode 12 85 13 [4,1,0,0,2,7,0,6,10,8,3] [12] [] t181027 = true := by
  decide +kernel
def t150045 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t150045_ok : checkTreeNode 12 85 12 [4,1,0,10,2,0,8,11,7,6,3] [] [] t150045 = true := by
  decide +kernel
def t150044 : CertTree := (.conflictDup 4 6 8 10)
theorem t150044_ok : checkTreeNode 12 85 12 [4,1,0,10,2,11,8,0,7,6,3] [] [] t150044 = true := by
  decide +kernel
def t150043 : CertTree := (.conflictDup 0 3 8 11)
theorem t150043_ok : checkTreeNode 12 85 12 [4,1,11,10,2,0,8,0,7,6,3] [] [] t150043 = true := by
  decide +kernel
def t150042 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150042_ok : checkTreeNode 12 85 12 [4,1,0,10,2,0,8,0,7,6,3] [11] [] t150042 = true := by
  decide +kernel
def t150041 : CertTree := (.conflictDup 4 7 8 11)
theorem t150041_ok : checkTreeNode 12 85 12 [4,1,0,0,2,10,8,7,11,6,3] [] [] t150041 = true := by
  decide +kernel
def t150040 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t150040_ok : checkTreeNode 12 85 12 [4,1,0,11,2,10,8,7,0,6,3] [] [] t150040 = true := by
  decide +kernel
def t150039 : CertTree := (.conflictDup 1 3 4 6)
theorem t150039_ok : checkTreeNode 12 85 12 [4,1,11,0,2,10,8,7,0,6,3] [] [] t150039 = true := by
  decide +kernel
def t150038 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150038_ok : checkTreeNode 12 85 12 [4,1,0,0,2,10,8,7,0,6,3] [11] [] t150038 = true := by
  decide +kernel
def t150037 : CertTree := (.branch false t181044 [(2,t181045),(3,t181046),(6,t181047)])
theorem t150037_ok : checkTreeNode 12 85 12 [4,1,0,0,2,8,0,7,11,6,3] [] [] t150037 = true := by
  dsimp only [t150037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181044_ok,t181045_ok,t181046_ok,t181047_ok]
  decide +kernel
def t150036 : CertTree := (.branch false t181040 [(2,t181041),(3,t181042),(8,t181043)])
theorem t150036_ok : checkTreeNode 12 85 12 [4,1,0,0,2,8,11,7,0,6,3] [] [] t150036 = true := by
  dsimp only [t150036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181040_ok,t181041_ok,t181042_ok,t181043_ok]
  decide +kernel
def t150035 : CertTree := (.branch false t181036 [(2,t181037),(6,t181038),(8,t181039)])
theorem t150035_ok : checkTreeNode 12 85 12 [4,1,0,11,2,8,0,7,0,6,3] [] [] t150035 = true := by
  dsimp only [t150035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181036_ok,t181037_ok,t181038_ok,t181039_ok]
  decide +kernel
def t150034 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t150034_ok : checkTreeNode 12 85 12 [4,1,11,0,2,8,0,7,0,6,3] [] [] t150034 = true := by
  decide +kernel
def t150033 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t150033_ok : checkTreeNode 12 85 12 [4,1,0,0,2,8,0,7,0,6,3] [11] [] t150033 = true := by
  decide +kernel
def t150032 : CertTree := (.dual 10003 [(526,p 0x4c8314418834518828c2),(527,p 0x44831439882c518828c2)] [])
theorem t150032_ok : checkTreeNode 12 85 12 [4,1,0,10,2,0,7,11,8,6,3] [] [] t150032 = true := by
  decide +kernel
def t150031 : CertTree := (.advance 3 5 t181035)
theorem t150031_ok : checkTreeNode 12 85 12 [4,1,0,10,2,11,7,0,8,6,3] [] [] t150031 = true := by
  dsimp only [t150031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181035_ok]
  decide +kernel
def t150030 : CertTree := (.conflictDup 1 3 3 5)
theorem t150030_ok : checkTreeNode 12 85 12 [4,1,11,10,2,0,7,0,8,6,3] [] [] t150030 = true := by
  decide +kernel
def t150029 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150029_ok : checkTreeNode 12 85 12 [4,1,0,10,2,0,7,0,8,6,3] [11] [] t150029 = true := by
  decide +kernel
def t150028 : CertTree := (.conflictDup 5 7 8 10)
theorem t150028_ok : checkTreeNode 12 85 12 [4,1,0,0,2,10,7,8,11,6,3] [] [] t150028 = true := by
  decide +kernel
def t150027 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t150027_ok : checkTreeNode 12 85 12 [4,1,0,11,2,10,7,8,0,6,3] [] [] t150027 = true := by
  decide +kernel
def t150026 : CertTree := (.conflictDup 1 3 4 6)
theorem t150026_ok : checkTreeNode 12 85 12 [4,1,11,0,2,10,7,8,0,6,3] [] [] t150026 = true := by
  decide +kernel
def t150025 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150025_ok : checkTreeNode 12 85 12 [4,1,0,0,2,10,7,8,0,6,3] [11] [] t150025 = true := by
  decide +kernel
def t150024 : CertTree := (.branch false t181031 [(2,t181032),(5,t181033),(7,t181034)])
theorem t150024_ok : checkTreeNode 12 85 12 [4,1,0,9,2,0,8,0,6,7,3] [] [] t150024 = true := by
  dsimp only [t150024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181031_ok,t181032_ok,t181033_ok,t181034_ok]
  decide +kernel
def t150023 : CertTree := (.branch false t181027 [(2,t181028),(3,t181029),(6,t181030)])
theorem t150023_ok : checkTreeNode 12 85 12 [4,1,0,0,2,7,0,6,10,8,3] [] [] t150023 = true := by
  dsimp only [t150023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181027_ok,t181028_ok,t181029_ok,t181030_ok]
  decide +kernel
def t110626 : CertTree := (.dual 10000 [(417,p 0x992628f2c518828c2),(416,p 0x890628f2c518828c2),(834,p 0x78c628b1c318818c2)] [])
theorem t110626_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,8,10,7,6,3] [] [] t110626 = true := by
  decide +kernel
def t110625 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t110625_ok : checkTreeNode 12 85 11 [4,1,0,0,2,10,8,0,7,6,3] [] [] t110625 = true := by
  decide +kernel
def t110624 : CertTree := (.branch false t150042 [(2,t150043),(5,t150044),(7,t150045)])
theorem t110624_ok : checkTreeNode 12 85 11 [4,1,0,10,2,0,8,0,7,6,3] [] [] t110624 = true := by
  dsimp only [t110624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150042_ok,t150043_ok,t150044_ok,t150045_ok]
  decide +kernel
def t110623 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t110623_ok : checkTreeNode 12 85 11 [4,1,10,0,2,0,8,0,7,6,3] [] [] t110623 = true := by
  decide +kernel
def t110622 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110622_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,8,0,7,6,3] [10] [] t110622 = true := by
  decide +kernel
def t110621 : CertTree := (.dual 10001 [(392,p 0x992628f2c518828c2),(588,p 0x890628d2c518828c2),(393,p 0x88e628b1c318818c2)] [])
theorem t110621_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,8,7,10,6,3] [] [] t110621 = true := by
  decide +kernel
def t110620 : CertTree := (.branch false t150038 [(2,t150039),(3,t150040),(8,t150041)])
theorem t110620_ok : checkTreeNode 12 85 11 [4,1,0,0,2,10,8,7,0,6,3] [] [] t110620 = true := by
  dsimp only [t110620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150038_ok,t150039_ok,t150040_ok,t150041_ok]
  decide +kernel
def t110619 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t110619_ok : checkTreeNode 12 85 11 [4,1,0,10,2,0,8,7,0,6,3] [] [] t110619 = true := by
  decide +kernel
def t110618 : CertTree := (.conflictDup 0 3 6 8)
theorem t110618_ok : checkTreeNode 12 85 11 [4,1,10,0,2,0,8,7,0,6,3] [] [] t110618 = true := by
  decide +kernel
def t110617 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110617_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,8,7,0,6,3] [10] [] t110617 = true := by
  decide +kernel
def t110616 : CertTree := (.branch false t150033 [(2,t150034),(3,t150035),(6,t150036),(8,t150037)])
theorem t110616_ok : checkTreeNode 12 85 11 [4,1,0,0,2,8,0,7,0,6,3] [] [] t110616 = true := by
  dsimp only [t110616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150033_ok,t150034_ok,t150035_ok,t150036_ok,t150037_ok]
  decide +kernel
def t110615 : CertTree := (.conflictDup 6 8 8 11)
theorem t110615_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,7,10,8,6,3] [] [] t110615 = true := by
  decide +kernel
def t110614 : CertTree := (.conflictDup 5 7 8 11)
theorem t110614_ok : checkTreeNode 12 85 11 [4,1,0,0,2,10,7,0,8,6,3] [] [] t110614 = true := by
  decide +kernel
def t110613 : CertTree := (.branch false t150029 [(2,t150030),(5,t150031),(7,t150032)])
theorem t110613_ok : checkTreeNode 12 85 11 [4,1,0,10,2,0,7,0,8,6,3] [] [] t110613 = true := by
  dsimp only [t110613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150029_ok,t150030_ok,t150031_ok,t150032_ok]
  decide +kernel
def t110612 : CertTree := (.dual 4 [(1,p 0x26420e3463142908),(1,p 0x42103463142908)] [])
theorem t110612_ok : checkTreeNode 12 85 11 [4,1,10,0,2,0,7,0,8,6,3] [] [] t110612 = true := by
  decide +kernel
def t110611 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t110611_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,7,0,8,6,3] [10] [] t110611 = true := by
  decide +kernel
def t110610 : CertTree := (.dual 10000 [(476,p 0x992628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t110610_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,7,8,10,6,3] [] [] t110610 = true := by
  decide +kernel
def t110609 : CertTree := (.branch false t150025 [(2,t150026),(3,t150027),(8,t150028)])
theorem t110609_ok : checkTreeNode 12 85 11 [4,1,0,0,2,10,7,8,0,6,3] [] [] t110609 = true := by
  dsimp only [t110609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150025_ok,t150026_ok,t150027_ok,t150028_ok]
  decide +kernel
def t110608 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t110608_ok : checkTreeNode 12 85 11 [4,1,0,10,2,0,7,8,0,6,3] [] [] t110608 = true := by
  decide +kernel
def t110607 : CertTree := (.conflictDup 0 3 6 8)
theorem t110607_ok : checkTreeNode 12 85 11 [4,1,10,0,2,0,7,8,0,6,3] [] [] t110607 = true := by
  decide +kernel
def t110606 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t110606_ok : checkTreeNode 12 85 11 [4,1,0,0,2,0,7,8,0,6,3] [10] [] t110606 = true := by
  decide +kernel
def t110605 : CertTree := (.advance 3 5 t150024)
theorem t110605_ok : checkTreeNode 12 85 11 [4,1,0,9,2,0,8,0,6,7,3] [] [] t110605 = true := by
  dsimp only [t110605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150024_ok]
  decide +kernel
def t110604 : CertTree := (.advance 9 11 t150023)
theorem t110604_ok : checkTreeNode 12 85 11 [4,1,0,0,2,7,0,6,10,8,3] [] [] t110604 = true := by
  dsimp only [t110604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150023_ok]
  decide +kernel
def t110603 : CertTree := (.dual 10006 [(270,p 0x5cb4a05a4e2d261692913c618830c2),(271,p 0x5cb4a05a4e2d2614929134618830c2),(1081,p 0x992940b1c318818c2)] [])
theorem t110603_ok : checkTreeNode 12 85 11 [4,1,0,0,2,7,10,6,0,8,3] [] [] t110603 = true := by
  decide +kernel
def t110602 : CertTree := (.dual 11 [(1,p 0x5cb4a0a90730839439c834618828c2),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t110602_ok : checkTreeNode 12 85 11 [4,1,0,10,2,7,0,6,0,8,3] [] [] t110602 = true := by
  decide +kernel
def t110601 : CertTree := (.conflictDup 1 3 9 11)
theorem t110601_ok : checkTreeNode 12 85 11 [4,1,10,0,2,7,0,6,0,8,3] [] [] t110601 = true := by
  decide +kernel
def t110600 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110600_ok : checkTreeNode 12 85 11 [4,1,0,0,2,7,0,6,0,8,3] [10] [] t110600 = true := by
  decide +kernel
def t72566 : CertTree := (.branch false t110622 [(2,t110623),(3,t110624),(5,t110625),(7,t110626)])
theorem t72566_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,8,0,7,6,3] [] [] t72566 = true := by
  dsimp only [t72566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110622_ok,t110623_ok,t110624_ok,t110625_ok,t110626_ok]
  decide +kernel
def t72565 : CertTree := (.branch false t110617 [(2,t110618),(3,t110619),(5,t110620),(8,t110621)])
theorem t72565_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,8,7,0,6,3] [] [] t72565 = true := by
  dsimp only [t72565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110617_ok,t110618_ok,t110619_ok,t110620_ok,t110621_ok]
  decide +kernel
def t72564 : CertTree := (.advance 4 6 t110616)
theorem t72564_ok : checkTreeNode 12 85 10 [4,1,0,0,2,8,0,7,0,6,3] [] [] t72564 = true := by
  dsimp only [t72564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110616_ok]
  decide +kernel
def t72563 : CertTree := (.branch false t110611 [(2,t110612),(3,t110613),(5,t110614),(7,t110615)])
theorem t72563_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,7,0,8,6,3] [] [] t72563 = true := by
  dsimp only [t72563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110611_ok,t110612_ok,t110613_ok,t110614_ok,t110615_ok]
  decide +kernel
def t72562 : CertTree := (.branch false t110606 [(2,t110607),(3,t110608),(5,t110609),(8,t110610)])
theorem t72562_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,7,8,0,6,3] [] [] t72562 = true := by
  dsimp only [t72562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110606_ok,t110607_ok,t110608_ok,t110609_ok,t110610_ok]
  decide +kernel
def t72561 : CertTree := (.dual 9999 [(476,p 0x890628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t72561_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,8,9,6,7,3] [] [] t72561 = true := by
  decide +kernel
def t72560 : CertTree := (.dual 10000 [(3333,p 0x12840b1c318818c2),(3334,p 0x84202108)] [])
theorem t72560_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,8,0,6,7,3] [] [] t72560 = true := by
  decide +kernel
def t72559 : CertTree := (.advance 9 11 t110605)
theorem t72559_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,8,0,6,7,3] [] [] t72559 = true := by
  dsimp only [t72559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110605_ok]
  decide +kernel
def t72558 : CertTree := (.conflictDup 1 3 9 11)
theorem t72558_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,8,0,6,7,3] [] [] t72558 = true := by
  decide +kernel
def t72557 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72557_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,8,0,6,7,3] [9] [] t72557 = true := by
  decide +kernel
def t72556 : CertTree := (.dual 9999 [(476,p 0x890628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t72556_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,7,9,6,8,3] [] [] t72556 = true := by
  decide +kernel
def t72555 : CertTree := (.conflictDup 4 6 9 11)
theorem t72555_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,7,0,6,8,3] [] [] t72555 = true := by
  decide +kernel
def t72554 : CertTree := (.conflictDup 3 5 9 11)
theorem t72554_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,7,0,6,8,3] [] [] t72554 = true := by
  decide +kernel
def t72553 : CertTree := (.conflictDup 0 3 8 10)
theorem t72553_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,7,0,6,8,3] [] [] t72553 = true := by
  decide +kernel
def t72552 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72552_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,7,0,6,8,3] [9] [] t72552 = true := by
  decide +kernel
def t72551 : CertTree := (.conflictDup 6 8 8 10)
theorem t72551_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,9,6,8,7,3] [] [] t72551 = true := by
  decide +kernel
def t72550 : CertTree := (.dual 5 [(1,p 0x111ce60e728d1c318818c2),(1,p 0x739c58e18c4)] [])
theorem t72550_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,0,6,8,7,3] [] [] t72550 = true := by
  decide +kernel
def t72549 : CertTree := (.dual 10000 [(741,p 0x1544831439882c518828c2),(370,p 0x1344831431882c518828c2),(741,p 0x79a318a)] [])
theorem t72549_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,0,6,8,7,3] [] [] t72549 = true := by
  decide +kernel
def t72548 : CertTree := (.conflictDup 1 3 9 11)
theorem t72548_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,0,6,8,7,3] [] [] t72548 = true := by
  decide +kernel
def t72547 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t72547_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,0,6,8,7,3] [9] [] t72547 = true := by
  decide +kernel
def t72546 : CertTree := (.dual 9999 [(476,p 0x890628f2c518828c2),(476,p 0x890628d2c518828c2),(477,p 0x78e628b1c318818c2)] [])
theorem t72546_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,8,6,9,7,3] [] [] t72546 = true := by
  decide +kernel
def t72545 : CertTree := (.dual 9999 [(714,p 0x5cb4a05a4e252612928f34618828c2),(715,p 0xa92940b1c318818c2)] [])
theorem t72545_ok : checkTreeNode 12 85 10 [4,1,0,0,2,9,8,6,0,7,3] [] [] t72545 = true := by
  decide +kernel
def t72544 : CertTree := (.dual 10000 [(233,p 0x5cb4a05a4e4c8314398834618828c2),(465,p 0x5cb4a05a4e4c8314398834518828c2),(232,p 0x5cb4a0524e448314398834518828c2),(233,p 0xb92940d18c50e18c4),(116,p 0x29291a318a)] [])
theorem t72544_ok : checkTreeNode 12 85 10 [4,1,0,9,2,0,8,6,0,7,3] [] [] t72544 = true := by
  decide +kernel
def t72543 : CertTree := (.conflictDup 1 3 9 11)
theorem t72543_ok : checkTreeNode 12 85 10 [4,1,9,0,2,0,8,6,0,7,3] [] [] t72543 = true := by
  decide +kernel
def t72542 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t72542_ok : checkTreeNode 12 85 10 [4,1,0,0,2,0,8,6,0,7,3] [9] [] t72542 = true := by
  decide +kernel
def t72541 : CertTree := (.branch false t110600 [(2,t110601),(3,t110602),(6,t110603),(8,t110604)])
theorem t72541_ok : checkTreeNode 12 85 10 [4,1,0,0,2,7,0,6,0,8,3] [] [] t72541 = true := by
  dsimp only [t72541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110600_ok,t110601_ok,t110602_ok,t110603_ok,t110604_ok]
  decide +kernel
def t39119 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t39119_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,8,7,6,3] [] [] t39119 = true := by
  decide +kernel
def t39118 : CertTree := (.advance 9 11 t72566)
theorem t39118_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,8,0,7,6,3] [] [] t39118 = true := by
  dsimp only [t39118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72566_ok]
  decide +kernel
def t39117 : CertTree := (.dual 10001 [(1667,p 0x4d11ce60e728d1c318818c2),(1666,p 0x98e738b1c318818c2),(1667,p 0x44739c2108)] [])
theorem t39117_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,0,0,7,6,3] [] [] t39117 = true := by
  decide +kernel
def t39116 : CertTree := (.dual 10003 [(263,p 0x5d33c7314398834618828c2),(526,p 0x5d33c731431882c518828c2),(264,p 0x5d13c731431882c518828c2),(3947,p 0x89e318c)] [])
theorem t39116_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,0,0,7,6,3] [] [] t39116 = true := by
  decide +kernel
def t39115 : CertTree := (.conflictDup 1 3 9 11)
theorem t39115_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,0,0,7,6,3] [] [] t39115 = true := by
  decide +kernel
def t39114 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39114_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,0,7,6,3] [8] [] t39114 = true := by
  decide +kernel
def t39113 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t39113_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,7,8,6,3] [] [] t39113 = true := by
  decide +kernel
def t39112 : CertTree := (.advance 9 11 t72565)
theorem t39112_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,8,7,0,6,3] [] [] t39112 = true := by
  dsimp only [t39112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72565_ok]
  decide +kernel
def t39111 : CertTree := (.advance 9 11 t72564)
theorem t39111_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,0,7,0,6,3] [] [] t39111 = true := by
  dsimp only [t39111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72564_ok]
  decide +kernel
def t39110 : CertTree := (.dual 10000 [(741,p 0xb9694154c831439882c518828c2),(370,p 0xb96941344831431882c518828c2),(741,p 0x94a4318c)] [])
theorem t39110_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,0,7,0,6,3] [] [] t39110 = true := by
  decide +kernel
def t39109 : CertTree := (.conflictDup 1 3 9 11)
theorem t39109_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,0,7,0,6,3] [] [] t39109 = true := by
  decide +kernel
def t39108 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39108_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,7,0,6,3] [8] [] t39108 = true := by
  decide +kernel
def t39107 : CertTree := (.advance 9 11 t72563)
theorem t39107_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,7,0,8,6,3] [] [] t39107 = true := by
  dsimp only [t39107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72563_ok]
  decide +kernel
def t39106 : CertTree := (.advance 9 11 t72562)
theorem t39106_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,7,8,0,6,3] [] [] t39106 = true := by
  dsimp only [t39106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72562_ok]
  decide +kernel
def t39105 : CertTree := (.dual 10005 [(417,p 0xbae5a0e2d061482913c718838c2),(416,p 0x5d3210710830d1c318818c2),(834,p 0x2e890838b1c318818c2)] [])
theorem t39105_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,7,0,0,6,3] [] [] t39105 = true := by
  decide +kernel
def t39104 : CertTree := (.dual 10000 [(1111,p 0xbae520e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t39104_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,7,0,0,6,3] [] [] t39104 = true := by
  decide +kernel
def t39103 : CertTree := (.conflictDup 1 3 9 11)
theorem t39103_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,7,0,0,6,3] [] [] t39103 = true := by
  decide +kernel
def t39102 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t39102_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,7,0,0,6,3] [8] [] t39102 = true := by
  decide +kernel
def t39101 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t39101_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,8,6,7,3] [] [] t39101 = true := by
  decide +kernel
def t39100 : CertTree := (.branch false t72557 [(2,t72558),(3,t72559),(5,t72560),(7,t72561)])
theorem t39100_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,8,0,6,7,3] [] [] t39100 = true := by
  dsimp only [t39100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72557_ok,t72558_ok,t72559_ok,t72560_ok,t72561_ok]
  decide +kernel
def t39099 : CertTree := (.conflictDup 4 6 9 11)
theorem t39099_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,0,0,6,7,3] [] [] t39099 = true := by
  decide +kernel
def t39098 : CertTree := (.conflictDup 3 5 9 11)
theorem t39098_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,0,0,6,7,3] [] [] t39098 = true := by
  decide +kernel
def t39097 : CertTree := (.conflictDup 0 3 8 10)
theorem t39097_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,0,0,6,7,3] [] [] t39097 = true := by
  decide +kernel
def t39096 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t39096_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,0,6,7,3] [8] [] t39096 = true := by
  decide +kernel
def t39095 : CertTree := (.branch false t72552 [(2,t72553),(3,t72554),(5,t72555),(7,t72556)])
theorem t39095_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,7,0,6,8,3] [] [] t39095 = true := by
  dsimp only [t39095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72552_ok,t72553_ok,t72554_ok,t72555_ok,t72556_ok]
  decide +kernel
def t39094 : CertTree := (.dual 5001 [(64,p 0x172d4916a40b51ca9262912c518828c2),(449,p 0x172d4916a40b51c990628d2c518828c2),(128,p 0xb96a48a52088e628b1c318818c2)] [])
theorem t39094_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,7,8,6,0,3] [] [] t39094 = true := by
  decide +kernel
def t39093 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t39093_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,7,0,6,0,3] [] [] t39093 = true := by
  decide +kernel
def t39092 : CertTree := (.dual 10000 [(741,p 0x172d492e520e4c831439882c518828c2),(370,p 0x172d492e4a0e44731439882c518828c2),(741,p 0xa528318c)] [])
theorem t39092_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,7,0,6,0,3] [] [] t39092 = true := by
  decide +kernel
def t39091 : CertTree := (.dual 11 [(1,p 0x172d492e4a0e44831468a41852082902),(1,p 0x172d4926420e3c73142908),(1,p 0x5294)] [])
theorem t39091_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,7,0,6,0,3] [] [] t39091 = true := by
  decide +kernel
def t39090 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t39090_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,7,0,6,0,3] [8] [] t39090 = true := by
  decide +kernel
def t39089 : CertTree := (.branch false t72547 [(2,t72548),(3,t72549),(5,t72550),(6,t72551)])
theorem t39089_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,6,8,7,3] [] [] t39089 = true := by
  dsimp only [t39089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72547_ok,t72548_ok,t72549_ok,t72550_ok,t72551_ok]
  decide +kernel
def t39088 : CertTree := (.branch false t72542 [(2,t72543),(3,t72544),(5,t72545),(8,t72546)])
theorem t39088_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,8,6,0,7,3] [] [] t39088 = true := by
  dsimp only [t39088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72542_ok,t72543_ok,t72544_ok,t72545_ok,t72546_ok]
  decide +kernel
def t39087 : CertTree := (.conflictDup 4 6 9 11)
theorem t39087_ok : checkTreeNode 12 85 9 [4,1,0,0,2,8,0,6,0,7,3] [] [] t39087 = true := by
  decide +kernel
def t39086 : CertTree := (.conflictDup 3 5 9 11)
theorem t39086_ok : checkTreeNode 12 85 9 [4,1,0,8,2,0,0,6,0,7,3] [] [] t39086 = true := by
  decide +kernel
def t39085 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x25291e318c)] [])
theorem t39085_ok : checkTreeNode 12 85 9 [4,1,8,0,2,0,0,6,0,7,3] [] [] t39085 = true := by
  decide +kernel
def t39084 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39084_ok : checkTreeNode 12 85 9 [4,1,0,0,2,0,0,6,0,7,3] [8] [] t39084 = true := by
  decide +kernel
def t39083 : CertTree := (.advance 4 6 t72541)
theorem t39083_ok : checkTreeNode 12 85 9 [4,1,0,0,2,7,0,6,0,8,3] [] [] t39083 = true := by
  dsimp only [t39083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72541_ok]
  decide +kernel
def t39082 : CertTree := (.dual 10003 [(667,p 0x172d4916a41724e612728f34618830c2),(666,p 0x5cb52488e730b1c318818c2),(2000,p 0x5294)] [])
theorem t39082_ok : checkTreeNode 12 85 9 [4,1,0,0,2,7,0,6,8,0,3] [] [] t39082 = true := by
  decide +kernel
def t39081 : CertTree := (.dual 9999 [(588,p 0x175cb4a05a4e292612929134618828c2),(588,p 0x2ea92940b1c318818c2),(589,p 0x2e992940b1c318818c2)] [])
theorem t39081_ok : checkTreeNode 12 85 9 [4,1,0,0,2,7,8,6,0,0,3] [] [] t39081 = true := by
  decide +kernel
def t39080 : CertTree := (.dual 9998 [(278,p 0x175cb4a0b94730939441c834618830c2),(555,p 0x175cb4a0a92730839441c834618830c2),(1667,p 0x2a4a52)] [])
theorem t39080_ok : checkTreeNode 12 85 9 [4,1,0,8,2,7,0,6,0,0,3] [] [] t39080 = true := by
  decide +kernel
def t39079 : CertTree := (.conflictDup 1 3 4 6)
theorem t39079_ok : checkTreeNode 12 85 9 [4,1,8,0,2,7,0,6,0,0,3] [] [] t39079 = true := by
  decide +kernel
def t39078 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t39078_ok : checkTreeNode 12 85 9 [4,1,0,0,2,7,0,6,0,0,3] [8] [] t39078 = true := by
  decide +kernel
def t19407 : CertTree := (.branch false t39114 [(2,t39115),(3,t39116),(5,t39117),(6,t39118),(7,t39119)])
theorem t19407_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,0,7,6,3] [] [] t19407 = true := by
  dsimp only [t19407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39114_ok,t39115_ok,t39116_ok,t39117_ok,t39118_ok,t39119_ok]
  decide +kernel
def t19406 : CertTree := (.branch false t39108 [(2,t39109),(3,t39110),(5,t39111),(6,t39112),(8,t39113)])
theorem t19406_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,7,0,6,3] [] [] t19406 = true := by
  dsimp only [t19406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39108_ok,t39109_ok,t39110_ok,t39111_ok,t39112_ok,t39113_ok]
  decide +kernel
def t19405 : CertTree := (.branch false t39102 [(2,t39103),(3,t39104),(5,t39105),(7,t39106),(8,t39107)])
theorem t19405_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,7,0,0,6,3] [] [] t19405 = true := by
  dsimp only [t19405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39102_ok,t39103_ok,t39104_ok,t39105_ok,t39106_ok,t39107_ok]
  decide +kernel
def t19404 : CertTree := (.conflictDup 4 6 9 11)
theorem t19404_ok : checkTreeNode 12 85 8 [4,1,0,0,2,7,0,0,0,6,3] [] [] t19404 = true := by
  decide +kernel
def t19403 : CertTree := (.conflictDup 3 5 9 11)
theorem t19403_ok : checkTreeNode 12 85 8 [4,1,0,7,2,0,0,0,0,6,3] [] [] t19403 = true := by
  decide +kernel
def t19402 : CertTree := (.dual 1 [(1,p 0x4d13c63182108)] [])
theorem t19402_ok : checkTreeNode 12 85 8 [4,1,7,0,2,0,0,0,0,6,3] [] [] t19402 = true := by
  decide +kernel
def t19401 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t19401_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,0,0,6,3] [7] [] t19401 = true := by
  decide +kernel
def t19400 : CertTree := (.branch false t39096 [(2,t39097),(3,t39098),(5,t39099),(6,t39100),(7,t39101)])
theorem t19400_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,0,6,7,3] [] [] t19400 = true := by
  dsimp only [t19400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39096_ok,t39097_ok,t39098_ok,t39099_ok,t39100_ok,t39101_ok]
  decide +kernel
def t19399 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t19399_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,7,6,0,3] [] [] t19399 = true := by
  decide +kernel
def t19398 : CertTree := (.branch false t39090 [(2,t39091),(3,t39092),(5,t39093),(7,t39094),(9,t39095)])
theorem t19398_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,7,0,6,0,3] [] [] t19398 = true := by
  dsimp only [t19398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39090_ok,t39091_ok,t39092_ok,t39093_ok,t39094_ok,t39095_ok]
  decide +kernel
def t19397 : CertTree := (.dual 10002 [(513,p 0x2e5a925d724e612728f34618830c2),(513,p 0x2e5a925511ce60e728d1c318818c2),(256,p 0x2e5a924cf1ce60e728d1c318818c2),(513,p 0x172d492678e730b1c318818c2),(256,p 0xa5284210)] [])
theorem t19397_ok : checkTreeNode 12 85 8 [4,1,0,0,2,7,0,0,6,0,3] [] [] t19397 = true := by
  decide +kernel
def t19396 : CertTree := (.dual 10003 [(323,p 0x2e5a925d74c9314418834618830c2),(322,p 0x2e5a925d74c8314398834518828c2),(323,p 0x2e5a925d344731439882c518828c2)] [])
theorem t19396_ok : checkTreeNode 12 85 8 [4,1,0,7,2,0,0,0,6,0,3] [] [] t19396 = true := by
  decide +kernel
def t19395 : CertTree := (.dual 10000 [(370,p 0x2e5a925d344831468a41852082902),(741,p 0x2e5a925d344731468a41852082902),(370,p 0x1729492679a318a),(1112,p 0x2d4a2279a318a),(1481,p 0x39ce)] [])
theorem t19395_ok : checkTreeNode 12 85 8 [4,1,7,0,2,0,0,0,6,0,3] [] [] t19395 = true := by
  decide +kernel
def t19394 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t19394_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,0,6,0,3] [7] [] t19394 = true := by
  decide +kernel
def t19393 : CertTree := (.branch false t39084 [(2,t39085),(3,t39086),(5,t39087),(6,t39088),(8,t39089)])
theorem t19393_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,6,0,7,3] [] [] t19393 = true := by
  dsimp only [t19393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39084_ok,t39085_ok,t39086_ok,t39087_ok,t39088_ok,t39089_ok]
  decide +kernel
def t19392 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t19392_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,6,7,0,3] [] [] t19392 = true := by
  decide +kernel
def t19391 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t19391_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,7,6,0,0,3] [] [] t19391 = true := by
  decide +kernel
def t19390 : CertTree := (.branch false t39078 [(2,t39079),(3,t39080),(6,t39081),(8,t39082),(9,t39083)])
theorem t19390_ok : checkTreeNode 12 85 8 [4,1,0,0,2,7,0,6,0,0,3] [] [] t19390 = true := by
  dsimp only [t19390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39078_ok,t39079_ok,t39080_ok,t39081_ok,t39082_ok,t39083_ok]
  decide +kernel
def t19389 : CertTree := (.dual 10002 [(67,p 0x2eb9694174c8314398834618830c2),(671,p 0x2eb9694174c8314398834518828c2),(67,p 0x2eb9694154c8314398834518828c2),(202,p 0x2eb96941344731431882c518828c2),(604,p 0x5494a4318c)] [])
theorem t19389_ok : checkTreeNode 12 85 8 [4,1,0,7,2,0,0,6,0,0,3] [] [] t19389 = true := by
  decide +kernel
def t19388 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19388_ok : checkTreeNode 12 85 8 [4,1,7,0,2,0,0,6,0,0,3] [] [] t19388 = true := by
  decide +kernel
def t19387 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19387_ok : checkTreeNode 12 85 8 [4,1,0,0,2,0,0,6,0,0,3] [7] [] t19387 = true := by
  decide +kernel
def t8935 : CertTree := (.dual 8 [(1,p 0x5d75d320e61e68a41842082102),(1,p 0x5d344f1ce61a2108)] [])
theorem t8935_ok : checkTreeNode 12 85 7 [4,1,6,0,0,2,0,0,0,0,3] [] [] t8935 = true := by
  decide +kernel
def t8934 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f34518828c2),(1,p 0xbaeba641cc3cd2c418820c2),(2,p 0xbaeba241cc3cd24418820c2),(3,p 0xbae8a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t8934_ok : checkTreeNode 12 85 7 [4,1,0,0,0,2,0,0,0,0,3] [6] [] t8934 = true := by
  decide +kernel
def t8924 : CertTree := (.branch false t19401 [(2,t19402),(3,t19403),(5,t19404),(6,t19405),(7,t19406),(8,t19407)])
theorem t8924_ok : checkTreeNode 12 85 7 [4,1,0,0,2,0,0,0,0,6,3] [] [] t8924 = true := by
  dsimp only [t8924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19401_ok,t19402_ok,t19403_ok,t19404_ok,t19405_ok,t19406_ok,t19407_ok]
  decide +kernel
def t8923 : CertTree := (.branch false t19394 [(2,t19395),(3,t19396),(5,t19397),(6,t19398),(7,t19399),(9,t19400)])
theorem t8923_ok : checkTreeNode 12 85 7 [4,1,0,0,2,0,0,0,6,0,3] [] [] t8923 = true := by
  dsimp only [t8923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19394_ok,t19395_ok,t19396_ok,t19397_ok,t19398_ok,t19399_ok,t19400_ok]
  decide +kernel
def t8922 : CertTree := (.branch false t19387 [(2,t19388),(3,t19389),(5,t19390),(6,t19391),(8,t19392),(9,t19393)])
theorem t8922_ok : checkTreeNode 12 85 7 [4,1,0,0,2,0,0,6,0,0,3] [] [] t8922 = true := by
  dsimp only [t8922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19387_ok,t19388_ok,t19389_ok,t19390_ok,t19391_ok,t19392_ok,t19393_ok]
  decide +kernel
end Pure12L85
