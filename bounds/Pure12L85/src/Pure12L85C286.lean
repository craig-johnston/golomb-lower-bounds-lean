import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205044 : CertTree := (.conflictDup 4 6 6 9)
theorem t205044_ok : checkTreeNode 12 85 15 [1,5,0,3,14,10,8,12,4,7,2] [] [] t205044 = true := by
  decide +kernel
def t205043 : CertTree := (.conflictDup 0 4 7 10)
theorem t205043_ok : checkTreeNode 12 85 15 [1,5,14,3,0,10,8,12,4,7,2] [] [] t205043 = true := by
  decide +kernel
def t205042 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205042_ok : checkTreeNode 12 85 15 [1,5,0,3,0,10,8,12,4,7,2] [14] [] t205042 = true := by
  decide +kernel
def t205041 : CertTree := (.conflictDup 3 6 7 10)
theorem t205041_ok : checkTreeNode 12 85 15 [1,5,0,3,12,10,8,14,4,7,2] [] [] t205041 = true := by
  decide +kernel
def t205040 : CertTree := (.conflictDup 1 4 4 6)
theorem t205040_ok : checkTreeNode 12 85 15 [1,5,14,3,12,10,8,0,4,7,2] [] [] t205040 = true := by
  decide +kernel
def t205039 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205039_ok : checkTreeNode 12 85 15 [1,5,0,3,12,10,8,0,4,7,2] [14] [] t205039 = true := by
  decide +kernel
def t205038 : CertTree := (.conflictDup 3 6 7 11)
theorem t205038_ok : checkTreeNode 12 85 15 [1,5,0,3,14,8,10,12,4,7,2] [] [] t205038 = true := by
  decide +kernel
def t205037 : CertTree := (.conflictDup 0 4 7 10)
theorem t205037_ok : checkTreeNode 12 85 15 [1,5,14,3,0,8,10,12,4,7,2] [] [] t205037 = true := by
  decide +kernel
def t205036 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205036_ok : checkTreeNode 12 85 15 [1,5,0,3,0,8,10,12,4,7,2] [14] [] t205036 = true := by
  decide +kernel
def t205035 : CertTree := (.conflictDup 5 7 7 9)
theorem t205035_ok : checkTreeNode 12 85 15 [1,5,0,3,12,8,10,14,4,7,2] [] [] t205035 = true := by
  decide +kernel
def t205034 : CertTree := (.conflictDup 0 3 4 6)
theorem t205034_ok : checkTreeNode 12 85 15 [1,5,14,3,12,8,10,0,4,7,2] [] [] t205034 = true := by
  decide +kernel
def t205033 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205033_ok : checkTreeNode 12 85 15 [1,5,0,3,12,8,10,0,4,7,2] [14] [] t205033 = true := by
  decide +kernel
def t205032 : CertTree := (.conflictDup 5 7 7 10)
theorem t205032_ok : checkTreeNode 12 85 15 [1,5,0,3,7,9,14,8,4,11,2] [] [] t205032 = true := by
  decide +kernel
def t205031 : CertTree := (.conflictDup 2 4 8 11)
theorem t205031_ok : checkTreeNode 12 85 15 [1,5,14,3,7,9,0,8,4,11,2] [] [] t205031 = true := by
  decide +kernel
def t205030 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205030_ok : checkTreeNode 12 85 15 [1,5,0,3,7,9,0,8,4,11,2] [14] [] t205030 = true := by
  decide +kernel
def t205029 : CertTree := (.conflictDup 3 6 6 9)
theorem t205029_ok : checkTreeNode 12 85 15 [1,5,0,3,7,14,8,12,4,9,2] [] [] t205029 = true := by
  decide +kernel
def t205028 : CertTree := (.conflictDup 2 5 6 9)
theorem t205028_ok : checkTreeNode 12 85 15 [1,5,14,3,7,0,8,12,4,9,2] [] [] t205028 = true := by
  decide +kernel
def t205027 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205027_ok : checkTreeNode 12 85 15 [1,5,0,3,7,0,8,12,4,9,2] [14] [] t205027 = true := by
  decide +kernel
def t205026 : CertTree := (.conflictDup 4 7 7 10)
theorem t205026_ok : checkTreeNode 12 85 15 [1,5,0,3,7,12,8,14,4,9,2] [] [] t205026 = true := by
  decide +kernel
def t205025 : CertTree := (.conflictDup 0 3 5 7)
theorem t205025_ok : checkTreeNode 12 85 15 [1,5,14,3,7,12,8,0,4,9,2] [] [] t205025 = true := by
  decide +kernel
def t205024 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205024_ok : checkTreeNode 12 85 15 [1,5,0,3,7,12,8,0,4,9,2] [14] [] t205024 = true := by
  decide +kernel
def t194108 : CertTree := (.branch false t205042 [(2,t205043),(4,t205044)])
theorem t194108_ok : checkTreeNode 12 85 14 [1,5,0,3,0,10,8,12,4,7,2] [] [] t194108 = true := by
  dsimp only [t194108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205042_ok,t205043_ok,t205044_ok]
  decide +kernel
def t194107 : CertTree := (.branch false t205039 [(2,t205040),(7,t205041)])
theorem t194107_ok : checkTreeNode 12 85 14 [1,5,0,3,12,10,8,0,4,7,2] [] [] t194107 = true := by
  dsimp only [t194107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205039_ok,t205040_ok,t205041_ok]
  decide +kernel
def t194106 : CertTree := (.branch false t205036 [(2,t205037),(4,t205038)])
theorem t194106_ok : checkTreeNode 12 85 14 [1,5,0,3,0,8,10,12,4,7,2] [] [] t194106 = true := by
  dsimp only [t194106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205036_ok,t205037_ok,t205038_ok]
  decide +kernel
def t194105 : CertTree := (.branch false t205033 [(2,t205034),(7,t205035)])
theorem t194105_ok : checkTreeNode 12 85 14 [1,5,0,3,12,8,10,0,4,7,2] [] [] t194105 = true := by
  dsimp only [t194105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205033_ok,t205034_ok,t205035_ok]
  decide +kernel
def t194104 : CertTree := (.branch false t205030 [(2,t205031),(6,t205032)])
theorem t194104_ok : checkTreeNode 12 85 14 [1,5,0,3,7,9,0,8,4,11,2] [] [] t194104 = true := by
  dsimp only [t194104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205030_ok,t205031_ok,t205032_ok]
  decide +kernel
def t194103 : CertTree := (.branch false t205027 [(2,t205028),(5,t205029)])
theorem t194103_ok : checkTreeNode 12 85 14 [1,5,0,3,7,0,8,12,4,9,2] [] [] t194103 = true := by
  dsimp only [t194103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205027_ok,t205028_ok,t205029_ok]
  decide +kernel
def t194102 : CertTree := (.branch false t205024 [(2,t205025),(7,t205026)])
theorem t194102_ok : checkTreeNode 12 85 14 [1,5,0,3,7,12,8,0,4,9,2] [] [] t194102 = true := by
  dsimp only [t194102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205024_ok,t205025_ok,t205026_ok]
  decide +kernel
def t172414 : CertTree := (.advance 8 11 t194108)
theorem t172414_ok : checkTreeNode 12 85 13 [1,5,0,3,0,10,8,12,4,7,2] [] [] t172414 = true := by
  dsimp only [t172414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194108_ok]
  decide +kernel
def t172413 : CertTree := (.advance 8 11 t194107)
theorem t172413_ok : checkTreeNode 12 85 13 [1,5,0,3,12,10,8,0,4,7,2] [] [] t172413 = true := by
  dsimp only [t172413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194107_ok]
  decide +kernel
def t172412 : CertTree := (.conflictDup 0 3 5 7)
theorem t172412_ok : checkTreeNode 12 85 13 [1,5,12,3,0,10,8,0,4,7,2] [] [] t172412 = true := by
  decide +kernel
def t172411 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172411_ok : checkTreeNode 12 85 13 [1,5,0,3,0,10,8,0,4,7,2] [12] [] t172411 = true := by
  decide +kernel
def t172410 : CertTree := (.advance 8 11 t194106)
theorem t172410_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,10,12,4,7,2] [] [] t172410 = true := by
  dsimp only [t172410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194106_ok]
  decide +kernel
def t172409 : CertTree := (.advance 8 11 t194105)
theorem t172409_ok : checkTreeNode 12 85 13 [1,5,0,3,12,8,10,0,4,7,2] [] [] t172409 = true := by
  dsimp only [t172409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194105_ok]
  decide +kernel
def t172408 : CertTree := (.conflictDup 0 3 5 7)
theorem t172408_ok : checkTreeNode 12 85 13 [1,5,12,3,0,8,10,0,4,7,2] [] [] t172408 = true := by
  decide +kernel
def t172407 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172407_ok : checkTreeNode 12 85 13 [1,5,0,3,0,8,10,0,4,7,2] [12] [] t172407 = true := by
  decide +kernel
def t172406 : CertTree := (.advance 9 11 t194104)
theorem t172406_ok : checkTreeNode 12 85 13 [1,5,0,3,7,9,0,8,4,11,2] [] [] t172406 = true := by
  dsimp only [t172406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194104_ok]
  decide +kernel
def t172405 : CertTree := (.advance 8 10 t194103)
theorem t172405_ok : checkTreeNode 12 85 13 [1,5,0,3,7,0,8,12,4,9,2] [] [] t172405 = true := by
  dsimp only [t172405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194103_ok]
  decide +kernel
def t172404 : CertTree := (.advance 8 10 t194102)
theorem t172404_ok : checkTreeNode 12 85 13 [1,5,0,3,7,12,8,0,4,9,2] [] [] t172404 = true := by
  dsimp only [t172404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194102_ok]
  decide +kernel
def t172403 : CertTree := (.conflictDup 2 4 8 11)
theorem t172403_ok : checkTreeNode 12 85 13 [1,5,12,3,7,0,8,0,4,9,2] [] [] t172403 = true := by
  decide +kernel
def t172402 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172402_ok : checkTreeNode 12 85 13 [1,5,0,3,7,0,8,0,4,9,2] [12] [] t172402 = true := by
  decide +kernel
def t137910 : CertTree := (.branch false t172411 [(2,t172412),(4,t172413),(7,t172414)])
theorem t137910_ok : checkTreeNode 12 85 12 [1,5,0,3,0,10,8,0,4,7,2] [] [] t137910 = true := by
  dsimp only [t137910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172411_ok,t172412_ok,t172413_ok,t172414_ok]
  decide +kernel
def t137909 : CertTree := (.branch false t172407 [(2,t172408),(4,t172409),(7,t172410)])
theorem t137909_ok : checkTreeNode 12 85 12 [1,5,0,3,0,8,10,0,4,7,2] [] [] t137909 = true := by
  dsimp only [t137909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172407_ok,t172408_ok,t172409_ok,t172410_ok]
  decide +kernel
def t137908 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137908_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,7,11,4,8,2] [] [] t137908 = true := by
  decide +kernel
def t137907 : CertTree := (.conflictDup 3 5 8 11)
theorem t137907_ok : checkTreeNode 12 85 12 [1,5,0,3,11,9,7,0,4,8,2] [] [] t137907 = true := by
  decide +kernel
def t137906 : CertTree := (.conflictDup 2 4 8 11)
theorem t137906_ok : checkTreeNode 12 85 12 [1,5,11,3,0,9,7,0,4,8,2] [] [] t137906 = true := by
  decide +kernel
def t137905 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137905_ok : checkTreeNode 12 85 12 [1,5,0,3,0,9,7,0,4,8,2] [11] [] t137905 = true := by
  decide +kernel
def t137904 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t137904_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,11,9,4,8,2] [] [] t137904 = true := by
  decide +kernel
def t137903 : CertTree := (.conflictDup 3 5 8 11)
theorem t137903_ok : checkTreeNode 12 85 12 [1,5,0,3,11,7,0,9,4,8,2] [] [] t137903 = true := by
  decide +kernel
def t137902 : CertTree := (.conflictDup 2 4 8 11)
theorem t137902_ok : checkTreeNode 12 85 12 [1,5,11,3,0,7,0,9,4,8,2] [] [] t137902 = true := by
  decide +kernel
def t137901 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137901_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,0,9,4,8,2] [11] [] t137901 = true := by
  decide +kernel
def t137900 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137900_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,9,11,4,8,2] [] [] t137900 = true := by
  decide +kernel
def t137899 : CertTree := (.conflictDup 3 5 8 11)
theorem t137899_ok : checkTreeNode 12 85 12 [1,5,0,3,11,7,9,0,4,8,2] [] [] t137899 = true := by
  decide +kernel
def t137898 : CertTree := (.conflictDup 2 4 8 11)
theorem t137898_ok : checkTreeNode 12 85 12 [1,5,11,3,0,7,9,0,4,8,2] [] [] t137898 = true := by
  decide +kernel
def t137897 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137897_ok : checkTreeNode 12 85 12 [1,5,0,3,0,7,9,0,4,8,2] [11] [] t137897 = true := by
  decide +kernel
def t137896 : CertTree := (.advance 7 9 t172406)
theorem t137896_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,0,8,4,11,2] [] [] t137896 = true := by
  dsimp only [t137896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172406_ok]
  decide +kernel
def t137895 : CertTree := (.conflictDup 3 6 6 8)
theorem t137895_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,11,8,4,0,2] [] [] t137895 = true := by
  decide +kernel
def t137894 : CertTree := (.conflictDup 1 3 4 6)
theorem t137894_ok : checkTreeNode 12 85 12 [1,5,11,3,7,9,0,8,4,0,2] [] [] t137894 = true := by
  decide +kernel
def t137893 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137893_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,0,8,4,0,2] [11] [] t137893 = true := by
  decide +kernel
def t137892 : CertTree := (.branch false t172402 [(2,t172403),(5,t172404),(7,t172405)])
theorem t137892_ok : checkTreeNode 12 85 12 [1,5,0,3,7,0,8,0,4,9,2] [] [] t137892 = true := by
  dsimp only [t137892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172402_ok,t172403_ok,t172404_ok,t172405_ok]
  decide +kernel
def t137891 : CertTree := (.conflictDup 5 7 8 11)
theorem t137891_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,8,0,4,11,2] [] [] t137891 = true := by
  decide +kernel
def t137890 : CertTree := (.conflictDup 3 6 6 8)
theorem t137890_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,8,11,4,0,2] [] [] t137890 = true := by
  decide +kernel
def t137889 : CertTree := (.conflictDup 0 3 5 7)
theorem t137889_ok : checkTreeNode 12 85 12 [1,5,11,3,7,9,8,0,4,0,2] [] [] t137889 = true := by
  decide +kernel
def t137888 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137888_ok : checkTreeNode 12 85 12 [1,5,0,3,7,9,8,0,4,0,2] [11] [] t137888 = true := by
  decide +kernel
def t137887 : CertTree := (.conflictDup 7 9 9 11)
theorem t137887_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,0,9,4,11,2] [] [] t137887 = true := by
  decide +kernel
def t137886 : CertTree := (.dual 12 [(1,p 0xb96a48b5205a8e34618830c2)] [])
theorem t137886_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,11,9,4,0,2] [] [] t137886 = true := by
  decide +kernel
def t137885 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t137885_ok : checkTreeNode 12 85 12 [1,5,11,3,7,8,0,9,4,0,2] [] [] t137885 = true := by
  decide +kernel
def t137884 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t137884_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,0,9,4,0,2] [11] [] t137884 = true := by
  decide +kernel
def t137883 : CertTree := (.conflictDup 5 7 8 11)
theorem t137883_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,9,0,4,11,2] [] [] t137883 = true := by
  decide +kernel
def t137882 : CertTree := (.conflictDup 4 6 7 9)
theorem t137882_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,9,11,4,0,2] [] [] t137882 = true := by
  decide +kernel
def t137881 : CertTree := (.conflictDup 0 3 5 7)
theorem t137881_ok : checkTreeNode 12 85 12 [1,5,11,3,7,8,9,0,4,0,2] [] [] t137881 = true := by
  decide +kernel
def t137880 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t137880_ok : checkTreeNode 12 85 12 [1,5,0,3,7,8,9,0,4,0,2] [11] [] t137880 = true := by
  decide +kernel
def t99350 : CertTree := (.dual 10003 [(357,p 0x9a239482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x6962948)] [])
theorem t99350_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,8,10,4,7,2] [] [] t99350 = true := by
  decide +kernel
def t99349 : CertTree := (.advance 8 10 t137910)
theorem t99349_ok : checkTreeNode 12 85 11 [1,5,0,3,0,10,8,0,4,7,2] [] [] t99349 = true := by
  dsimp only [t99349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137910_ok]
  decide +kernel
def t99348 : CertTree := (.conflictDup 3 5 8 11)
theorem t99348_ok : checkTreeNode 12 85 11 [1,5,0,3,10,0,8,0,4,7,2] [] [] t99348 = true := by
  decide +kernel
def t99347 : CertTree := (.conflictDup 2 4 8 11)
theorem t99347_ok : checkTreeNode 12 85 11 [1,5,10,3,0,0,8,0,4,7,2] [] [] t99347 = true := by
  decide +kernel
def t99346 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t99346_ok : checkTreeNode 12 85 11 [1,5,0,3,0,0,8,0,4,7,2] [10] [] t99346 = true := by
  decide +kernel
def t99345 : CertTree := (.dual 10002 [(833,p 0x1320e61a314824418820c2),(834,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t99345_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,0,10,4,7,2] [] [] t99345 = true := by
  decide +kernel
def t99344 : CertTree := (.advance 8 10 t137909)
theorem t99344_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,10,0,4,7,2] [] [] t99344 = true := by
  dsimp only [t99344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137909_ok]
  decide +kernel
def t99343 : CertTree := (.conflictDup 3 5 8 11)
theorem t99343_ok : checkTreeNode 12 85 11 [1,5,0,3,10,8,0,0,4,7,2] [] [] t99343 = true := by
  decide +kernel
def t99342 : CertTree := (.conflictDup 2 4 8 11)
theorem t99342_ok : checkTreeNode 12 85 11 [1,5,10,3,0,8,0,0,4,7,2] [] [] t99342 = true := by
  decide +kernel
def t99341 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t99341_ok : checkTreeNode 12 85 11 [1,5,0,3,0,8,0,0,4,7,2] [10] [] t99341 = true := by
  decide +kernel
def t99340 : CertTree := (.conflictDup 3 5 9 11)
theorem t99340_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,0,7,4,10,2] [] [] t99340 = true := by
  decide +kernel
def t99339 : CertTree := (.conflictDup 4 6 6 8)
theorem t99339_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,10,7,4,0,2] [] [] t99339 = true := by
  decide +kernel
def t99338 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t99338_ok : checkTreeNode 12 85 11 [1,5,10,3,9,8,0,7,4,0,2] [] [] t99338 = true := by
  decide +kernel
def t99337 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99337_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,0,7,4,0,2] [10] [] t99337 = true := by
  decide +kernel
def t99336 : CertTree := (.branch false t137905 [(2,t137906),(4,t137907),(7,t137908)])
theorem t99336_ok : checkTreeNode 12 85 11 [1,5,0,3,0,9,7,0,4,8,2] [] [] t99336 = true := by
  dsimp only [t99336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137905_ok,t137906_ok,t137907_ok,t137908_ok]
  decide +kernel
def t99335 : CertTree := (.conflictDup 3 5 9 11)
theorem t99335_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,7,0,4,10,2] [] [] t99335 = true := by
  decide +kernel
def t99334 : CertTree := (.conflictDup 4 6 6 8)
theorem t99334_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,7,10,4,0,2] [] [] t99334 = true := by
  decide +kernel
def t99333 : CertTree := (.conflictDup 1 3 5 7)
theorem t99333_ok : checkTreeNode 12 85 11 [1,5,10,3,9,8,7,0,4,0,2] [] [] t99333 = true := by
  decide +kernel
def t99332 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99332_ok : checkTreeNode 12 85 11 [1,5,0,3,9,8,7,0,4,0,2] [10] [] t99332 = true := by
  decide +kernel
def t99331 : CertTree := (.conflictDup 5 7 8 11)
theorem t99331_ok : checkTreeNode 12 85 11 [1,5,0,3,8,9,7,0,4,10,2] [] [] t99331 = true := by
  decide +kernel
def t99330 : CertTree := (.conflictDup 4 6 6 8)
theorem t99330_ok : checkTreeNode 12 85 11 [1,5,0,3,8,9,7,10,4,0,2] [] [] t99330 = true := by
  decide +kernel
def t99329 : CertTree := (.conflictDup 0 3 5 7)
theorem t99329_ok : checkTreeNode 12 85 11 [1,5,10,3,8,9,7,0,4,0,2] [] [] t99329 = true := by
  decide +kernel
def t99328 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99328_ok : checkTreeNode 12 85 11 [1,5,0,3,8,9,7,0,4,0,2] [10] [] t99328 = true := by
  decide +kernel
def t99327 : CertTree := (.branch false t137901 [(2,t137902),(4,t137903),(6,t137904)])
theorem t99327_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,0,9,4,8,2] [] [] t99327 = true := by
  dsimp only [t99327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137901_ok,t137902_ok,t137903_ok,t137904_ok]
  decide +kernel
def t99326 : CertTree := (.branch false t137897 [(2,t137898),(4,t137899),(7,t137900)])
theorem t99326_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,9,0,4,8,2] [] [] t99326 = true := by
  dsimp only [t99326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137897_ok,t137898_ok,t137899_ok,t137900_ok]
  decide +kernel
def t99325 : CertTree := (.dual 10003 [(357,p 0x2239482c418820c2),(1072,p 0x1e31482c418820c2),(357,p 0x162948)] [])
theorem t99325_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,10,8,4,9,2] [] [] t99325 = true := by
  decide +kernel
def t99324 : CertTree := (.conflictDup 3 5 8 10)
theorem t99324_ok : checkTreeNode 12 85 11 [1,5,0,3,10,7,0,8,4,9,2] [] [] t99324 = true := by
  decide +kernel
def t99323 : CertTree := (.conflictDup 1 3 8 11)
theorem t99323_ok : checkTreeNode 12 85 11 [1,5,10,3,0,7,0,8,4,9,2] [] [] t99323 = true := by
  decide +kernel
def t99322 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99322_ok : checkTreeNode 12 85 11 [1,5,0,3,0,7,0,8,4,9,2] [10] [] t99322 = true := by
  decide +kernel
def t99321 : CertTree := (.conflictDup 3 5 9 11)
theorem t99321_ok : checkTreeNode 12 85 11 [1,5,0,3,9,7,8,0,4,10,2] [] [] t99321 = true := by
  decide +kernel
def t99320 : CertTree := (.dual 10000 [(153,p 0x172d4916a40b51c5a8c3c618830c2),(229,p 0x172d4916a40b51c528c2c418820c2),(1068,p 0x5cb5245a9024418820c2)] [])
theorem t99320_ok : checkTreeNode 12 85 11 [1,5,0,3,9,7,8,10,4,0,2] [] [] t99320 = true := by
  decide +kernel
def t99319 : CertTree := (.conflictDup 1 3 5 7)
theorem t99319_ok : checkTreeNode 12 85 11 [1,5,10,3,9,7,8,0,4,0,2] [] [] t99319 = true := by
  decide +kernel
def t99318 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99318_ok : checkTreeNode 12 85 11 [1,5,0,3,9,7,8,0,4,0,2] [10] [] t99318 = true := by
  decide +kernel
def t99317 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t99317_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,0,9,4,10,2] [] [] t99317 = true := by
  decide +kernel
def t99316 : CertTree := (.dual 10000 [(153,p 0x172d4916a40b51c5a8c3c618830c2),(229,p 0x172d4916a40b51c528c2c418820c2),(1068,p 0x5cb5245a9024418820c2)] [])
theorem t99316_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,10,9,4,0,2] [] [] t99316 = true := by
  decide +kernel
def t99315 : CertTree := (.conflictDup 2 4 7 9)
theorem t99315_ok : checkTreeNode 12 85 11 [1,5,10,3,8,7,0,9,4,0,2] [] [] t99315 = true := by
  decide +kernel
def t99314 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t99314_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,0,9,4,0,2] [10] [] t99314 = true := by
  decide +kernel
def t99313 : CertTree := (.conflictDup 5 7 8 11)
theorem t99313_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,9,0,4,10,2] [] [] t99313 = true := by
  decide +kernel
def t99312 : CertTree := (.dual 10000 [(153,p 0x172d4916a40b51c5a8c3c618830c2),(229,p 0x172d4916a40b51c528c2c418820c2),(1068,p 0x5cb5245a9024418820c2)] [])
theorem t99312_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,9,10,4,0,2] [] [] t99312 = true := by
  decide +kernel
def t99311 : CertTree := (.conflictDup 0 3 5 7)
theorem t99311_ok : checkTreeNode 12 85 11 [1,5,10,3,8,7,9,0,4,0,2] [] [] t99311 = true := by
  decide +kernel
def t99310 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t99310_ok : checkTreeNode 12 85 11 [1,5,0,3,8,7,9,0,4,0,2] [10] [] t99310 = true := by
  decide +kernel
def t99309 : CertTree := (.branch false t137893 [(2,t137894),(6,t137895),(9,t137896)])
theorem t99309_ok : checkTreeNode 12 85 11 [1,5,0,3,7,9,0,8,4,0,2] [] [] t99309 = true := by
  dsimp only [t99309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137893_ok,t137894_ok,t137895_ok,t137896_ok]
  decide +kernel
def t99308 : CertTree := (.advance 9 11 t137892)
theorem t99308_ok : checkTreeNode 12 85 11 [1,5,0,3,7,0,8,0,4,9,2] [] [] t99308 = true := by
  dsimp only [t99308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137892_ok]
  decide +kernel
def t99307 : CertTree := (.branch false t137888 [(2,t137889),(7,t137890),(9,t137891)])
theorem t99307_ok : checkTreeNode 12 85 11 [1,5,0,3,7,9,8,0,4,0,2] [] [] t99307 = true := by
  dsimp only [t99307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137888_ok,t137889_ok,t137890_ok,t137891_ok]
  decide +kernel
def t99306 : CertTree := (.branch false t137884 [(2,t137885),(6,t137886),(9,t137887)])
theorem t99306_ok : checkTreeNode 12 85 11 [1,5,0,3,7,8,0,9,4,0,2] [] [] t99306 = true := by
  dsimp only [t99306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137884_ok,t137885_ok,t137886_ok,t137887_ok]
  decide +kernel
def t99305 : CertTree := (.branch false t137880 [(2,t137881),(7,t137882),(9,t137883)])
theorem t99305_ok : checkTreeNode 12 85 11 [1,5,0,3,7,8,9,0,4,0,2] [] [] t99305 = true := by
  dsimp only [t99305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137880_ok,t137881_ok,t137882_ok,t137883_ok]
  decide +kernel
def t61447 : CertTree := (.branch false t99346 [(2,t99347),(4,t99348),(5,t99349),(7,t99350)])
theorem t61447_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,8,0,4,7,2] [] [] t61447 = true := by
  dsimp only [t61447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99346_ok,t99347_ok,t99348_ok,t99349_ok,t99350_ok]
  decide +kernel
def t61446 : CertTree := (.branch false t99341 [(2,t99342),(4,t99343),(6,t99344),(7,t99345)])
theorem t61446_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,0,4,7,2] [] [] t61446 = true := by
  dsimp only [t61446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99341_ok,t99342_ok,t99343_ok,t99344_ok,t99345_ok]
  decide +kernel
def t61445 : CertTree := (.conflictDup 7 9 9 11)
theorem t61445_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,7,4,9,2] [] [] t61445 = true := by
  decide +kernel
def t61444 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61444_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,9,7,4,0,2] [] [] t61444 = true := by
  decide +kernel
def t61443 : CertTree := (.branch false t99337 [(2,t99338),(6,t99339),(9,t99340)])
theorem t61443_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,0,7,4,0,2] [] [] t61443 = true := by
  dsimp only [t61443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99337_ok,t99338_ok,t99339_ok,t99340_ok]
  decide +kernel
def t61442 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t61442_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,0,7,4,0,2] [] [] t61442 = true := by
  decide +kernel
def t61441 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61441_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,0,7,4,0,2] [9] [] t61441 = true := by
  decide +kernel
def t61440 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t61440_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,7,9,4,8,2] [] [] t61440 = true := by
  decide +kernel
def t61439 : CertTree := (.advance 9 11 t99336)
theorem t61439_ok : checkTreeNode 12 85 10 [1,5,0,3,0,9,7,0,4,8,2] [] [] t61439 = true := by
  dsimp only [t61439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99336_ok]
  decide +kernel
def t61438 : CertTree := (.conflictDup 3 5 8 10)
theorem t61438_ok : checkTreeNode 12 85 10 [1,5,0,3,9,0,7,0,4,8,2] [] [] t61438 = true := by
  decide +kernel
def t61437 : CertTree := (.conflictDup 1 3 8 11)
theorem t61437_ok : checkTreeNode 12 85 10 [1,5,9,3,0,0,7,0,4,8,2] [] [] t61437 = true := by
  decide +kernel
def t61436 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t61436_ok : checkTreeNode 12 85 10 [1,5,0,3,0,0,7,0,4,8,2] [9] [] t61436 = true := by
  decide +kernel
def t61435 : CertTree := (.conflictDup 5 7 8 11)
theorem t61435_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,0,4,9,2] [] [] t61435 = true := by
  decide +kernel
def t61434 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61434_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,9,4,0,2] [] [] t61434 = true := by
  decide +kernel
def t61433 : CertTree := (.branch false t99332 [(2,t99333),(7,t99334),(9,t99335)])
theorem t61433_ok : checkTreeNode 12 85 10 [1,5,0,3,9,8,7,0,4,0,2] [] [] t61433 = true := by
  dsimp only [t61433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99332_ok,t99333_ok,t99334_ok,t99335_ok]
  decide +kernel
def t61432 : CertTree := (.conflictDup 0 3 5 7)
theorem t61432_ok : checkTreeNode 12 85 10 [1,5,9,3,0,8,7,0,4,0,2] [] [] t61432 = true := by
  decide +kernel
def t61431 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61431_ok : checkTreeNode 12 85 10 [1,5,0,3,0,8,7,0,4,0,2] [9] [] t61431 = true := by
  decide +kernel
def t61430 : CertTree := (.conflictDup 3 5 9 11)
theorem t61430_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,7,0,4,9,2] [] [] t61430 = true := by
  decide +kernel
def t61429 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61429_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,7,9,4,0,2] [] [] t61429 = true := by
  decide +kernel
def t61428 : CertTree := (.branch false t99328 [(2,t99329),(7,t99330),(9,t99331)])
theorem t61428_ok : checkTreeNode 12 85 10 [1,5,0,3,8,9,7,0,4,0,2] [] [] t61428 = true := by
  dsimp only [t61428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99328_ok,t99329_ok,t99330_ok,t99331_ok]
  decide +kernel
def t61427 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61427_ok : checkTreeNode 12 85 10 [1,5,9,3,8,0,7,0,4,0,2] [] [] t61427 = true := by
  decide +kernel
def t61426 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61426_ok : checkTreeNode 12 85 10 [1,5,0,3,8,0,7,0,4,0,2] [9] [] t61426 = true := by
  decide +kernel
def t61425 : CertTree := (.advance 9 11 t99327)
theorem t61425_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,9,4,8,2] [] [] t61425 = true := by
  dsimp only [t61425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99327_ok]
  decide +kernel
def t61424 : CertTree := (.advance 9 11 t99326)
theorem t61424_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,9,0,4,8,2] [] [] t61424 = true := by
  dsimp only [t61424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99326_ok]
  decide +kernel
def t61423 : CertTree := (.conflictDup 3 5 8 10)
theorem t61423_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,0,0,4,8,2] [] [] t61423 = true := by
  decide +kernel
def t61422 : CertTree := (.conflictDup 1 3 8 11)
theorem t61422_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,0,0,4,8,2] [] [] t61422 = true := by
  decide +kernel
def t61421 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t61421_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,0,4,8,2] [9] [] t61421 = true := by
  decide +kernel
def t61420 : CertTree := (.branch false t99322 [(2,t99323),(4,t99324),(6,t99325)])
theorem t61420_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,8,4,9,2] [] [] t61420 = true := by
  dsimp only [t61420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99322_ok,t99323_ok,t99324_ok,t99325_ok]
  decide +kernel
def t61419 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61419_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,9,8,4,0,2] [] [] t61419 = true := by
  decide +kernel
def t61418 : CertTree := (.conflictDup 3 5 7 9)
theorem t61418_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,0,8,4,0,2] [] [] t61418 = true := by
  decide +kernel
def t61417 : CertTree := (.conflictDup 2 4 7 9)
theorem t61417_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,0,8,4,0,2] [] [] t61417 = true := by
  decide +kernel
def t61416 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61416_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,0,8,4,0,2] [9] [] t61416 = true := by
  decide +kernel
def t61415 : CertTree := (.conflictDup 5 7 8 11)
theorem t61415_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,0,4,9,2] [] [] t61415 = true := by
  decide +kernel
def t61414 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61414_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,9,4,0,2] [] [] t61414 = true := by
  decide +kernel
def t61413 : CertTree := (.branch false t99318 [(2,t99319),(7,t99320),(9,t99321)])
theorem t61413_ok : checkTreeNode 12 85 10 [1,5,0,3,9,7,8,0,4,0,2] [] [] t61413 = true := by
  dsimp only [t61413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99318_ok,t99319_ok,t99320_ok,t99321_ok]
  decide +kernel
def t61412 : CertTree := (.conflictDup 0 3 5 7)
theorem t61412_ok : checkTreeNode 12 85 10 [1,5,9,3,0,7,8,0,4,0,2] [] [] t61412 = true := by
  decide +kernel
def t61411 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t61411_ok : checkTreeNode 12 85 10 [1,5,0,3,0,7,8,0,4,0,2] [9] [] t61411 = true := by
  decide +kernel
def t61410 : CertTree := (.conflictDup 3 5 9 11)
theorem t61410_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,0,0,4,9,2] [] [] t61410 = true := by
  decide +kernel
def t61409 : CertTree := (.branch false t99314 [(2,t99315),(6,t99316),(9,t99317)])
theorem t61409_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,0,9,4,0,2] [] [] t61409 = true := by
  dsimp only [t61409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99314_ok,t99315_ok,t99316_ok,t99317_ok]
  decide +kernel
def t61408 : CertTree := (.branch false t99310 [(2,t99311),(7,t99312),(9,t99313)])
theorem t61408_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,9,0,4,0,2] [] [] t61408 = true := by
  dsimp only [t61408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99310_ok,t99311_ok,t99312_ok,t99313_ok]
  decide +kernel
def t61407 : CertTree := (.conflictDup 0 3 4 6)
theorem t61407_ok : checkTreeNode 12 85 10 [1,5,9,3,8,7,0,0,4,0,2] [] [] t61407 = true := by
  decide +kernel
def t61406 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61406_ok : checkTreeNode 12 85 10 [1,5,0,3,8,7,0,0,4,0,2] [9] [] t61406 = true := by
  decide +kernel
def t61405 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t61405_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,0,8,4,9,2] [] [] t61405 = true := by
  decide +kernel
def t61404 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61404_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,9,8,4,0,2] [] [] t61404 = true := by
  decide +kernel
def t61403 : CertTree := (.advance 3 5 t99309)
theorem t61403_ok : checkTreeNode 12 85 10 [1,5,0,3,7,9,0,8,4,0,2] [] [] t61403 = true := by
  dsimp only [t61403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99309_ok]
  decide +kernel
def t61402 : CertTree := (.conflictDup 2 4 7 9)
theorem t61402_ok : checkTreeNode 12 85 10 [1,5,9,3,7,0,0,8,4,0,2] [] [] t61402 = true := by
  decide +kernel
def t61401 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61401_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,0,8,4,0,2] [9] [] t61401 = true := by
  decide +kernel
def t61400 : CertTree := (.advance 3 5 t99308)
theorem t61400_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,8,0,4,9,2] [] [] t61400 = true := by
  dsimp only [t61400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99308_ok]
  decide +kernel
def t61399 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t61399_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,8,9,4,0,2] [] [] t61399 = true := by
  decide +kernel
def t61398 : CertTree := (.advance 3 5 t99307)
theorem t61398_ok : checkTreeNode 12 85 10 [1,5,0,3,7,9,8,0,4,0,2] [] [] t61398 = true := by
  dsimp only [t61398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99307_ok]
  decide +kernel
def t61397 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t61397_ok : checkTreeNode 12 85 10 [1,5,9,3,7,0,8,0,4,0,2] [] [] t61397 = true := by
  decide +kernel
def t61396 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t61396_ok : checkTreeNode 12 85 10 [1,5,0,3,7,0,8,0,4,0,2] [9] [] t61396 = true := by
  decide +kernel
def t61395 : CertTree := (.conflictDup 4 6 8 11)
theorem t61395_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,0,0,4,9,2] [] [] t61395 = true := by
  decide +kernel
def t61394 : CertTree := (.advance 3 5 t99306)
theorem t61394_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,0,9,4,0,2] [] [] t61394 = true := by
  dsimp only [t61394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99306_ok]
  decide +kernel
def t61393 : CertTree := (.advance 3 5 t99305)
theorem t61393_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,9,0,4,0,2] [] [] t61393 = true := by
  dsimp only [t61393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99305_ok]
  decide +kernel
def t61392 : CertTree := (.conflictDup 0 3 4 6)
theorem t61392_ok : checkTreeNode 12 85 10 [1,5,9,3,7,8,0,0,4,0,2] [] [] t61392 = true := by
  decide +kernel
def t61391 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t61391_ok : checkTreeNode 12 85 10 [1,5,0,3,7,8,0,0,4,0,2] [9] [] t61391 = true := by
  decide +kernel
def t32637 : CertTree := (.dual 10002 [(833,p 0x2679a314824418820c2),(834,p 0x2279a294824418820c2),(4166,p 0x79a294a)] [])
theorem t32637_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,8,4,7,2] [] [] t32637 = true := by
  decide +kernel
def t32636 : CertTree := (.advance 9 11 t61447)
theorem t32636_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,8,0,4,7,2] [] [] t32636 = true := by
  dsimp only [t32636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61447_ok]
  decide +kernel
def t32635 : CertTree := (.advance 9 11 t61446)
theorem t32635_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,0,0,4,7,2] [] [] t32635 = true := by
  dsimp only [t32635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61446_ok]
  decide +kernel
def t32634 : CertTree := (.conflictDup 3 5 8 10)
theorem t32634_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,0,0,4,7,2] [] [] t32634 = true := by
  decide +kernel
def t32633 : CertTree := (.conflictDup 1 3 8 11)
theorem t32633_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,0,0,4,7,2] [] [] t32633 = true := by
  decide +kernel
def t32632 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t32632_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,0,4,7,2] [8] [] t32632 = true := by
  decide +kernel
def t32631 : CertTree := (.dual 10002 [(833,p 0x2679a314824418820c2),(834,p 0x2279a294824418820c2),(4166,p 0x79a294a)] [])
theorem t32631_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,7,4,8,2] [] [] t32631 = true := by
  decide +kernel
def t32630 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32630_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,8,7,4,0,2] [] [] t32630 = true := by
  decide +kernel
def t32629 : CertTree := (.branch false t61441 [(2,t61442),(4,t61443),(6,t61444),(9,t61445)])
theorem t32629_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,0,7,4,0,2] [] [] t32629 = true := by
  dsimp only [t32629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61441_ok,t61442_ok,t61443_ok,t61444_ok,t61445_ok]
  decide +kernel
def t32628 : CertTree := (.conflictDup 3 5 7 9)
theorem t32628_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,0,7,4,0,2] [] [] t32628 = true := by
  decide +kernel
def t32627 : CertTree := (.conflictDup 2 4 7 9)
theorem t32627_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,0,7,4,0,2] [] [] t32627 = true := by
  decide +kernel
def t32626 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t32626_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,0,7,4,0,2] [8] [] t32626 = true := by
  decide +kernel
def t32625 : CertTree := (.branch false t61436 [(2,t61437),(4,t61438),(5,t61439),(7,t61440)])
theorem t32625_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,0,4,8,2] [] [] t32625 = true := by
  dsimp only [t32625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61436_ok,t61437_ok,t61438_ok,t61439_ok,t61440_ok]
  decide +kernel
def t32624 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32624_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,8,4,0,2] [] [] t32624 = true := by
  decide +kernel
def t32623 : CertTree := (.branch false t61431 [(2,t61432),(4,t61433),(7,t61434),(9,t61435)])
theorem t32623_ok : checkTreeNode 12 85 9 [1,5,0,3,0,8,7,0,4,0,2] [] [] t32623 = true := by
  dsimp only [t32623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61431_ok,t61432_ok,t61433_ok,t61434_ok,t61435_ok]
  decide +kernel
def t32622 : CertTree := (.branch false t61426 [(2,t61427),(5,t61428),(7,t61429),(9,t61430)])
theorem t32622_ok : checkTreeNode 12 85 9 [1,5,0,3,8,0,7,0,4,0,2] [] [] t32622 = true := by
  dsimp only [t32622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61426_ok,t61427_ok,t61428_ok,t61429_ok,t61430_ok]
  decide +kernel
def t32621 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32621_ok : checkTreeNode 12 85 9 [1,5,8,3,0,0,7,0,4,0,2] [] [] t32621 = true := by
  decide +kernel
def t32620 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t32620_ok : checkTreeNode 12 85 9 [1,5,0,3,0,0,7,0,4,0,2] [8] [] t32620 = true := by
  decide +kernel
def t32619 : CertTree := (.branch false t61421 [(2,t61422),(4,t61423),(6,t61424),(7,t61425)])
theorem t32619_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,0,4,8,2] [] [] t32619 = true := by
  dsimp only [t32619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61421_ok,t61422_ok,t61423_ok,t61424_ok,t61425_ok]
  decide +kernel
def t32618 : CertTree := (.branch false t61416 [(2,t61417),(4,t61418),(6,t61419),(9,t61420)])
theorem t32618_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,8,4,0,2] [] [] t32618 = true := by
  dsimp only [t32618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61416_ok,t61417_ok,t61418_ok,t61419_ok,t61420_ok]
  decide +kernel
def t32617 : CertTree := (.branch false t61411 [(2,t61412),(4,t61413),(7,t61414),(9,t61415)])
theorem t32617_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,8,0,4,0,2] [] [] t32617 = true := by
  dsimp only [t32617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61411_ok,t61412_ok,t61413_ok,t61414_ok,t61415_ok]
  decide +kernel
def t32616 : CertTree := (.branch false t61406 [(2,t61407),(6,t61408),(7,t61409),(9,t61410)])
theorem t32616_ok : checkTreeNode 12 85 9 [1,5,0,3,8,7,0,0,4,0,2] [] [] t32616 = true := by
  dsimp only [t32616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61406_ok,t61407_ok,t61408_ok,t61409_ok,t61410_ok]
  decide +kernel
def t32615 : CertTree := (.dual 10000 [(714,p 0x172d492e992730f18a40a51852882942),(1429,p 0x2e5a924d11ce61a2948)] [])
theorem t32615_ok : checkTreeNode 12 85 9 [1,5,8,3,0,7,0,0,4,0,2] [] [] t32615 = true := by
  decide +kernel
def t32614 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t32614_ok : checkTreeNode 12 85 9 [1,5,0,3,0,7,0,0,4,0,2] [8] [] t32614 = true := by
  decide +kernel
def t32613 : CertTree := (.conflictDup 3 5 9 11)
theorem t32613_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,0,0,4,8,2] [] [] t32613 = true := by
  decide +kernel
def t32612 : CertTree := (.branch false t61401 [(2,t61402),(5,t61403),(6,t61404),(9,t61405)])
theorem t32612_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,0,8,4,0,2] [] [] t32612 = true := by
  dsimp only [t32612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61401_ok,t61402_ok,t61403_ok,t61404_ok,t61405_ok]
  decide +kernel
def t32611 : CertTree := (.branch false t61396 [(2,t61397),(5,t61398),(7,t61399),(9,t61400)])
theorem t32611_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,8,0,4,0,2] [] [] t32611 = true := by
  dsimp only [t32611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61396_ok,t61397_ok,t61398_ok,t61399_ok,t61400_ok]
  decide +kernel
def t32610 : CertTree := (.branch false t61391 [(2,t61392),(6,t61393),(7,t61394),(9,t61395)])
theorem t32610_ok : checkTreeNode 12 85 9 [1,5,0,3,7,8,0,0,4,0,2] [] [] t32610 = true := by
  dsimp only [t32610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61391_ok,t61392_ok,t61393_ok,t61394_ok,t61395_ok]
  decide +kernel
def t32609 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t32609_ok : checkTreeNode 12 85 9 [1,5,8,3,7,0,0,0,4,0,2] [] [] t32609 = true := by
  decide +kernel
def t32608 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t32608_ok : checkTreeNode 12 85 9 [1,5,0,3,7,0,0,0,4,0,2] [8] [] t32608 = true := by
  decide +kernel
def t16347 : CertTree := (.branch false t32632 [(2,t32633),(4,t32634),(5,t32635),(6,t32636),(7,t32637)])
theorem t16347_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,0,4,7,2] [] [] t16347 = true := by
  dsimp only [t16347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32632_ok,t32633_ok,t32634_ok,t32635_ok,t32636_ok,t32637_ok]
  decide +kernel
def t16346 : CertTree := (.branch false t32626 [(2,t32627),(4,t32628),(5,t32629),(6,t32630),(9,t32631)])
theorem t16346_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,7,4,0,2] [] [] t16346 = true := by
  dsimp only [t16346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32626_ok,t32627_ok,t32628_ok,t32629_ok,t32630_ok,t32631_ok]
  decide +kernel
def t16345 : CertTree := (.branch false t32620 [(2,t32621),(4,t32622),(5,t32623),(7,t32624),(9,t32625)])
theorem t16345_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,7,0,4,0,2] [] [] t16345 = true := by
  dsimp only [t16345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32620_ok,t32621_ok,t32622_ok,t32623_ok,t32624_ok,t32625_ok]
  decide +kernel
def t16344 : CertTree := (.branch false t32614 [(2,t32615),(4,t32616),(6,t32617),(7,t32618),(9,t32619)])
theorem t16344_ok : checkTreeNode 12 85 8 [1,5,0,3,0,7,0,0,4,0,2] [] [] t16344 = true := by
  dsimp only [t16344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32614_ok,t32615_ok,t32616_ok,t32617_ok,t32618_ok,t32619_ok]
  decide +kernel
def t16343 : CertTree := (.branch false t32608 [(2,t32609),(5,t32610),(6,t32611),(7,t32612),(9,t32613)])
theorem t16343_ok : checkTreeNode 12 85 8 [1,5,0,3,7,0,0,0,4,0,2] [] [] t16343 = true := by
  dsimp only [t16343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32608_ok,t32609_ok,t32610_ok,t32611_ok,t32612_ok,t32613_ok]
  decide +kernel
def t16342 : CertTree := (.dual 10000 [(111,p 0x2e5a925d34cf1ca40c51862883142),(1111,p 0xb96a4974d13c62902946),(667,p 0x5cb5248a279a2948)] [])
theorem t16342_ok : checkTreeNode 12 85 8 [1,5,7,3,0,0,0,0,4,0,2] [] [] t16342 = true := by
  decide +kernel
def t16341 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t16341_ok : checkTreeNode 12 85 8 [1,5,0,3,0,0,0,0,4,0,2] [7] [] t16341 = true := by
  decide +kernel
def t7576 : CertTree := (.branch false t16341 [(2,t16342),(4,t16343),(5,t16344),(6,t16345),(7,t16346),(9,t16347)])
theorem t7576_ok : checkTreeNode 12 85 7 [1,5,0,3,0,0,0,0,4,0,2] [] [] t7576 = true := by
  dsimp only [t7576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16341_ok,t16342_ok,t16343_ok,t16344_ok,t16345_ok,t16346_ok,t16347_ok]
  decide +kernel
def t2939 : CertTree := (.dual 10003 [(252,p 0x5cb524bae99e39481ca3162882),(151,p 0x5cb524ba689e394818a3122082),(889,p 0x5cb524ba689e314814a3122082),(101,p 0x5cb52499e79a294814a3122082),(285,p 0x2e5a923cf14a50e1882),(67,p 0x1729491e318c)] [])
theorem t2939_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,0,0,4,0,2] [] [] t2939 = true := by
  decide +kernel
def t2938 : CertTree := (.advance 0 2 t7576)
theorem t2938_ok : checkTreeNode 12 85 6 [1,5,0,3,0,0,0,0,4,0,2] [] [] t2938 = true := by
  dsimp only [t2938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7576_ok]
  decide +kernel
end Pure12L85
