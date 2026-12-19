import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203095 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t203095_ok : checkTreeNode 12 85 15 [1,5,0,11,8,13,4,14,2,7,3] [] [] t203095 = true := by
  decide +kernel
def t203094 : CertTree := (.conflictDup 2 4 4 7)
theorem t203094_ok : checkTreeNode 12 85 15 [1,5,14,11,8,13,4,0,2,7,3] [] [] t203094 = true := by
  decide +kernel
def t203093 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203093_ok : checkTreeNode 12 85 15 [1,5,0,11,8,13,4,0,2,7,3] [14] [] t203093 = true := by
  decide +kernel
def t203092 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t203092_ok : checkTreeNode 12 85 15 [1,5,0,8,13,11,4,14,2,7,3] [] [] t203092 = true := by
  decide +kernel
def t203091 : CertTree := (.conflictDup 0 4 4 7)
theorem t203091_ok : checkTreeNode 12 85 15 [1,5,14,8,13,11,4,0,2,7,3] [] [] t203091 = true := by
  decide +kernel
def t203090 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203090_ok : checkTreeNode 12 85 15 [1,5,0,8,13,11,4,0,2,7,3] [14] [] t203090 = true := by
  decide +kernel
def t203089 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t203089_ok : checkTreeNode 12 85 15 [1,5,0,8,11,13,4,14,2,7,3] [] [] t203089 = true := by
  decide +kernel
def t203088 : CertTree := (.conflictDup 0 4 4 7)
theorem t203088_ok : checkTreeNode 12 85 15 [1,5,14,8,11,13,4,0,2,7,3] [] [] t203088 = true := by
  decide +kernel
def t203087 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203087_ok : checkTreeNode 12 85 15 [1,5,0,8,11,13,4,0,2,7,3] [14] [] t203087 = true := by
  decide +kernel
def t203086 : CertTree := (.conflictDup 4 6 7 9)
theorem t203086_ok : checkTreeNode 12 85 15 [1,5,0,8,9,7,4,14,2,10,3] [] [] t203086 = true := by
  decide +kernel
def t203085 : CertTree := (.conflictDup 0 3 4 7)
theorem t203085_ok : checkTreeNode 12 85 15 [1,5,14,8,9,7,4,0,2,10,3] [] [] t203085 = true := by
  decide +kernel
def t203084 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203084_ok : checkTreeNode 12 85 15 [1,5,0,8,9,7,4,0,2,10,3] [14] [] t203084 = true := by
  decide +kernel
def t203083 : CertTree := (.conflictDup 0 4 7 11)
theorem t203083_ok : checkTreeNode 12 85 15 [1,5,12,9,7,0,4,14,2,8,3] [] [] t203083 = true := by
  decide +kernel
def t203082 : CertTree := (.conflictDup 0 3 5 7)
theorem t203082_ok : checkTreeNode 12 85 15 [1,5,12,9,7,14,4,0,2,8,3] [] [] t203082 = true := by
  decide +kernel
def t203081 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203081_ok : checkTreeNode 12 85 15 [1,5,12,9,7,0,4,0,2,8,3] [14] [] t203081 = true := by
  decide +kernel
def t203080 : CertTree := (.conflictDup 1 4 7 10)
theorem t203080_ok : checkTreeNode 12 85 15 [1,5,12,7,9,0,4,14,2,8,3] [] [] t203080 = true := by
  decide +kernel
def t203079 : CertTree := (.conflictDup 0 3 5 7)
theorem t203079_ok : checkTreeNode 12 85 15 [1,5,12,7,9,14,4,0,2,8,3] [] [] t203079 = true := by
  decide +kernel
def t203078 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203078_ok : checkTreeNode 12 85 15 [1,5,12,7,9,0,4,0,2,8,3] [14] [] t203078 = true := by
  decide +kernel
def t190097 : CertTree := (.conflictDup 3 5 6 9)
theorem t190097_ok : checkTreeNode 12 85 14 [1,5,0,11,8,0,4,13,2,7,3] [] [] t190097 = true := by
  decide +kernel
def t190096 : CertTree := (.branch false t203093 [(2,t203094),(7,t203095)])
theorem t190096_ok : checkTreeNode 12 85 14 [1,5,0,11,8,13,4,0,2,7,3] [] [] t190096 = true := by
  dsimp only [t190096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203093_ok,t203094_ok,t203095_ok]
  decide +kernel
def t190095 : CertTree := (.conflictDup 0 3 3 5)
theorem t190095_ok : checkTreeNode 12 85 14 [1,5,13,11,8,0,4,0,2,7,3] [] [] t190095 = true := by
  decide +kernel
def t190094 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190094_ok : checkTreeNode 12 85 14 [1,5,0,11,8,0,4,0,2,7,3] [13] [] t190094 = true := by
  decide +kernel
def t190093 : CertTree := (.conflictDup 5 7 7 9)
theorem t190093_ok : checkTreeNode 12 85 14 [1,5,0,8,0,11,4,13,2,7,3] [] [] t190093 = true := by
  decide +kernel
def t190092 : CertTree := (.branch false t203090 [(2,t203091),(7,t203092)])
theorem t190092_ok : checkTreeNode 12 85 14 [1,5,0,8,13,11,4,0,2,7,3] [] [] t190092 = true := by
  dsimp only [t190092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203090_ok,t203091_ok,t203092_ok]
  decide +kernel
def t190091 : CertTree := (.dual 10 [(1,p 0x2e5a0e25061e3148)] [])
theorem t190091_ok : checkTreeNode 12 85 14 [1,5,13,8,0,11,4,0,2,7,3] [] [] t190091 = true := by
  decide +kernel
def t190090 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t190090_ok : checkTreeNode 12 85 14 [1,5,0,8,0,11,4,0,2,7,3] [13] [] t190090 = true := by
  decide +kernel
def t190089 : CertTree := (.conflictDup 3 5 6 9)
theorem t190089_ok : checkTreeNode 12 85 14 [1,5,0,8,11,0,4,13,2,7,3] [] [] t190089 = true := by
  decide +kernel
def t190088 : CertTree := (.branch false t203087 [(2,t203088),(7,t203089)])
theorem t190088_ok : checkTreeNode 12 85 14 [1,5,0,8,11,13,4,0,2,7,3] [] [] t190088 = true := by
  dsimp only [t190088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203087_ok,t203088_ok,t203089_ok]
  decide +kernel
def t190087 : CertTree := (.conflictDup 0 3 3 5)
theorem t190087_ok : checkTreeNode 12 85 14 [1,5,13,8,11,0,4,0,2,7,3] [] [] t190087 = true := by
  decide +kernel
def t190086 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t190086_ok : checkTreeNode 12 85 14 [1,5,0,8,11,0,4,0,2,7,3] [13] [] t190086 = true := by
  decide +kernel
def t190085 : CertTree := (.branch false t203084 [(2,t203085),(7,t203086)])
theorem t190085_ok : checkTreeNode 12 85 14 [1,5,0,8,9,7,4,0,2,10,3] [] [] t190085 = true := by
  dsimp only [t190085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203084_ok,t203085_ok,t203086_ok]
  decide +kernel
def t190084 : CertTree := (.branch false t203081 [(5,t203082),(7,t203083)])
theorem t190084_ok : checkTreeNode 12 85 14 [1,5,12,9,7,0,4,0,2,8,3] [] [] t190084 = true := by
  dsimp only [t190084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203081_ok,t203082_ok,t203083_ok]
  decide +kernel
def t190083 : CertTree := (.branch false t203078 [(5,t203079),(7,t203080)])
theorem t190083_ok : checkTreeNode 12 85 14 [1,5,12,7,9,0,4,0,2,8,3] [] [] t190083 = true := by
  dsimp only [t190083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203078_ok,t203079_ok,t203080_ok]
  decide +kernel
def t164125 : CertTree := (.branch false t190094 [(2,t190095),(5,t190096),(7,t190097)])
theorem t164125_ok : checkTreeNode 12 85 13 [1,5,0,11,8,0,4,0,2,7,3] [] [] t164125 = true := by
  dsimp only [t164125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190094_ok,t190095_ok,t190096_ok,t190097_ok]
  decide +kernel
def t164124 : CertTree := (.branch false t190090 [(2,t190091),(4,t190092),(7,t190093)])
theorem t164124_ok : checkTreeNode 12 85 13 [1,5,0,8,0,11,4,0,2,7,3] [] [] t164124 = true := by
  dsimp only [t164124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190090_ok,t190091_ok,t190092_ok,t190093_ok]
  decide +kernel
def t164123 : CertTree := (.branch false t190086 [(2,t190087),(5,t190088),(7,t190089)])
theorem t164123_ok : checkTreeNode 12 85 13 [1,5,0,8,11,0,4,0,2,7,3] [] [] t164123 = true := by
  dsimp only [t164123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190086_ok,t190087_ok,t190088_ok,t190089_ok]
  decide +kernel
def t164122 : CertTree := (.advance 9 11 t190085)
theorem t164122_ok : checkTreeNode 12 85 13 [1,5,0,8,9,7,4,0,2,10,3] [] [] t164122 = true := by
  dsimp only [t164122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190085_ok]
  decide +kernel
def t164121 : CertTree := (.conflictDup 3 5 6 8)
theorem t164121_ok : checkTreeNode 12 85 13 [1,5,0,9,7,0,4,12,2,8,3] [] [] t164121 = true := by
  decide +kernel
def t164120 : CertTree := (.conflictDup 3 5 5 7)
theorem t164120_ok : checkTreeNode 12 85 13 [1,5,0,9,7,12,4,0,2,8,3] [] [] t164120 = true := by
  decide +kernel
def t164119 : CertTree := (.advance 8 11 t190084)
theorem t164119_ok : checkTreeNode 12 85 13 [1,5,12,9,7,0,4,0,2,8,3] [] [] t164119 = true := by
  dsimp only [t164119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190084_ok]
  decide +kernel
def t164118 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164118_ok : checkTreeNode 12 85 13 [1,5,0,9,7,0,4,0,2,8,3] [12] [] t164118 = true := by
  decide +kernel
def t164117 : CertTree := (.conflictDup 3 5 6 8)
theorem t164117_ok : checkTreeNode 12 85 13 [1,5,0,7,9,0,4,12,2,8,3] [] [] t164117 = true := by
  decide +kernel
def t164116 : CertTree := (.conflictDup 3 5 5 7)
theorem t164116_ok : checkTreeNode 12 85 13 [1,5,0,7,9,12,4,0,2,8,3] [] [] t164116 = true := by
  decide +kernel
def t164115 : CertTree := (.advance 8 11 t190083)
theorem t164115_ok : checkTreeNode 12 85 13 [1,5,12,7,9,0,4,0,2,8,3] [] [] t164115 = true := by
  dsimp only [t164115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190083_ok]
  decide +kernel
def t164114 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164114_ok : checkTreeNode 12 85 13 [1,5,0,7,9,0,4,0,2,8,3] [12] [] t164114 = true := by
  decide +kernel
def t126700 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126700_ok : checkTreeNode 12 85 12 [1,5,0,0,8,0,4,11,2,7,3] [] [] t126700 = true := by
  decide +kernel
def t126699 : CertTree := (.dual 4 [(1,p 0x992838b1c318818c2),(1,p 0x1218c6)] [])
theorem t126699_ok : checkTreeNode 12 85 12 [1,5,0,0,8,11,4,0,2,7,3] [] [] t126699 = true := by
  decide +kernel
def t126698 : CertTree := (.advance 8 11 t164125)
theorem t126698_ok : checkTreeNode 12 85 12 [1,5,0,11,8,0,4,0,2,7,3] [] [] t126698 = true := by
  dsimp only [t126698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164125_ok]
  decide +kernel
def t126697 : CertTree := (.dual 5 [(1,p 0xa92838f18c5162106),(2,p 0x63182108)] [])
theorem t126697_ok : checkTreeNode 12 85 12 [1,5,11,0,8,0,4,0,2,7,3] [] [] t126697 = true := by
  decide +kernel
def t126696 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t126696_ok : checkTreeNode 12 85 12 [1,5,0,0,8,0,4,0,2,7,3] [11] [] t126696 = true := by
  decide +kernel
def t126695 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126695_ok : checkTreeNode 12 85 12 [1,5,0,8,0,0,4,11,2,7,3] [] [] t126695 = true := by
  decide +kernel
def t126694 : CertTree := (.advance 8 11 t164124)
theorem t126694_ok : checkTreeNode 12 85 12 [1,5,0,8,0,11,4,0,2,7,3] [] [] t126694 = true := by
  dsimp only [t126694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164124_ok]
  decide +kernel
def t126693 : CertTree := (.advance 8 11 t164123)
theorem t126693_ok : checkTreeNode 12 85 12 [1,5,0,8,11,0,4,0,2,7,3] [] [] t126693 = true := by
  dsimp only [t126693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164123_ok]
  decide +kernel
def t126692 : CertTree := (.dual 5 [(1,p 0x54941c79a2948),(2,p 0x1a294a)] [])
theorem t126692_ok : checkTreeNode 12 85 12 [1,5,11,8,0,0,4,0,2,7,3] [] [] t126692 = true := by
  decide +kernel
def t126691 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t126691_ok : checkTreeNode 12 85 12 [1,5,0,8,0,0,4,0,2,7,3] [11] [] t126691 = true := by
  decide +kernel
def t126690 : CertTree := (.advance 8 10 t164122)
theorem t126690_ok : checkTreeNode 12 85 12 [1,5,0,8,9,7,4,0,2,10,3] [] [] t126690 = true := by
  dsimp only [t126690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164122_ok]
  decide +kernel
def t126689 : CertTree := (.branch false t164118 [(2,t164119),(5,t164120),(7,t164121)])
theorem t126689_ok : checkTreeNode 12 85 12 [1,5,0,9,7,0,4,0,2,8,3] [] [] t126689 = true := by
  dsimp only [t126689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164118_ok,t164119_ok,t164120_ok,t164121_ok]
  decide +kernel
def t126688 : CertTree := (.branch false t164114 [(2,t164115),(5,t164116),(7,t164117)])
theorem t126688_ok : checkTreeNode 12 85 12 [1,5,0,7,9,0,4,0,2,8,3] [] [] t126688 = true := by
  dsimp only [t126688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164114_ok,t164115_ok,t164116_ok,t164117_ok]
  decide +kernel
def t89904 : CertTree := (.branch false t126696 [(2,t126697),(3,t126698),(5,t126699),(7,t126700)])
theorem t89904_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,4,0,2,7,3] [] [] t89904 = true := by
  dsimp only [t89904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126696_ok,t126697_ok,t126698_ok,t126699_ok,t126700_ok]
  decide +kernel
def t89903 : CertTree := (.branch false t126691 [(2,t126692),(4,t126693),(5,t126694),(7,t126695)])
theorem t89903_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,4,0,2,7,3] [] [] t89903 = true := by
  dsimp only [t89903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126691_ok,t126692_ok,t126693_ok,t126694_ok,t126695_ok]
  decide +kernel
def t89902 : CertTree := (.conflictDup 4 6 8 11)
theorem t89902_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,4,0,2,10,3] [] [] t89902 = true := by
  decide +kernel
def t89901 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89901_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,4,10,2,0,3] [] [] t89901 = true := by
  decide +kernel
def t89900 : CertTree := (.conflictDup 2 4 4 7)
theorem t89900_ok : checkTreeNode 12 85 11 [1,5,10,9,8,7,4,0,2,0,3] [] [] t89900 = true := by
  decide +kernel
def t89899 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89899_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,4,0,2,0,3] [10] [] t89899 = true := by
  decide +kernel
def t89898 : CertTree := (.advance 5 7 t126690)
theorem t89898_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,4,0,2,10,3] [] [] t89898 = true := by
  dsimp only [t89898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126690_ok]
  decide +kernel
def t89897 : CertTree := (.conflictDup 4 6 6 9)
theorem t89897_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,4,10,2,0,3] [] [] t89897 = true := by
  decide +kernel
def t89896 : CertTree := (.conflictDup 0 3 4 6)
theorem t89896_ok : checkTreeNode 12 85 11 [1,5,10,8,9,7,4,0,2,0,3] [] [] t89896 = true := by
  decide +kernel
def t89895 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89895_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,4,0,2,0,3] [10] [] t89895 = true := by
  decide +kernel
def t89894 : CertTree := (.conflictDup 1 3 9 11)
theorem t89894_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,4,0,2,10,3] [] [] t89894 = true := by
  decide +kernel
def t89893 : CertTree := (.conflictDup 4 6 6 9)
theorem t89893_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,4,10,2,0,3] [] [] t89893 = true := by
  decide +kernel
def t89892 : CertTree := (.dual 10001 [(833,p 0x2e5a924c941c4a0c),(834,p 0x2e5a924c941c420c),(833,p 0x5cb5244210)] [])
theorem t89892_ok : checkTreeNode 12 85 11 [1,5,8,10,9,7,4,0,2,0,3] [] [] t89892 = true := by
  decide +kernel
def t89891 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t89891_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,4,0,2,0,3] [10] [] t89891 = true := by
  decide +kernel
def t89890 : CertTree := (.advance 9 11 t126689)
theorem t89890_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,4,0,2,8,3] [] [] t89890 = true := by
  dsimp only [t89890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126689_ok]
  decide +kernel
def t89889 : CertTree := (.conflictDup 4 6 8 11)
theorem t89889_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,4,0,2,10,3] [] [] t89889 = true := by
  decide +kernel
def t89888 : CertTree := (.conflictDup 5 7 7 9)
theorem t89888_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,4,10,2,0,3] [] [] t89888 = true := by
  decide +kernel
def t89887 : CertTree := (.conflictDup 2 4 4 7)
theorem t89887_ok : checkTreeNode 12 85 11 [1,5,10,9,7,8,4,0,2,0,3] [] [] t89887 = true := by
  decide +kernel
def t89886 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89886_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,4,0,2,0,3] [10] [] t89886 = true := by
  decide +kernel
def t89885 : CertTree := (.conflictDup 7 9 9 11)
theorem t89885_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,4,10,2,9,3] [] [] t89885 = true := by
  decide +kernel
def t89884 : CertTree := (.conflictDup 5 7 8 11)
theorem t89884_ok : checkTreeNode 12 85 11 [1,5,0,8,7,10,4,0,2,9,3] [] [] t89884 = true := by
  decide +kernel
def t89883 : CertTree := (.conflictDup 1 3 3 5)
theorem t89883_ok : checkTreeNode 12 85 11 [1,5,10,8,7,0,4,0,2,9,3] [] [] t89883 = true := by
  decide +kernel
def t89882 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89882_ok : checkTreeNode 12 85 11 [1,5,0,8,7,0,4,0,2,9,3] [10] [] t89882 = true := by
  decide +kernel
def t89881 : CertTree := (.conflictDup 5 7 9 11)
theorem t89881_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,4,0,2,10,3] [] [] t89881 = true := by
  decide +kernel
def t89880 : CertTree := (.conflictDup 4 6 6 9)
theorem t89880_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,4,10,2,0,3] [] [] t89880 = true := by
  decide +kernel
def t89879 : CertTree := (.conflictDup 0 3 4 6)
theorem t89879_ok : checkTreeNode 12 85 11 [1,5,10,8,7,9,4,0,2,0,3] [] [] t89879 = true := by
  decide +kernel
def t89878 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89878_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,4,0,2,0,3] [10] [] t89878 = true := by
  decide +kernel
def t89877 : CertTree := (.advance 9 11 t126688)
theorem t89877_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,4,0,2,8,3] [] [] t89877 = true := by
  dsimp only [t89877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126688_ok]
  decide +kernel
def t89876 : CertTree := (.conflictDup 5 7 8 10)
theorem t89876_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,4,0,2,10,3] [] [] t89876 = true := by
  decide +kernel
def t89875 : CertTree := (.conflictDup 5 7 7 9)
theorem t89875_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,4,10,2,0,3] [] [] t89875 = true := by
  decide +kernel
def t89874 : CertTree := (.conflictDup 2 4 4 6)
theorem t89874_ok : checkTreeNode 12 85 11 [1,5,10,7,9,8,4,0,2,0,3] [] [] t89874 = true := by
  decide +kernel
def t89873 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89873_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,4,0,2,0,3] [10] [] t89873 = true := by
  decide +kernel
def t89872 : CertTree := (.conflictDup 7 9 9 11)
theorem t89872_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,4,10,2,9,3] [] [] t89872 = true := by
  decide +kernel
def t89871 : CertTree := (.conflictDup 5 7 8 11)
theorem t89871_ok : checkTreeNode 12 85 11 [1,5,0,7,8,10,4,0,2,9,3] [] [] t89871 = true := by
  decide +kernel
def t89870 : CertTree := (.conflictDup 1 3 3 5)
theorem t89870_ok : checkTreeNode 12 85 11 [1,5,10,7,8,0,4,0,2,9,3] [] [] t89870 = true := by
  decide +kernel
def t89869 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t89869_ok : checkTreeNode 12 85 11 [1,5,0,7,8,0,4,0,2,9,3] [10] [] t89869 = true := by
  decide +kernel
def t89868 : CertTree := (.conflictDup 5 7 9 11)
theorem t89868_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,4,0,2,10,3] [] [] t89868 = true := by
  decide +kernel
def t89867 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t89867_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,4,10,2,0,3] [] [] t89867 = true := by
  decide +kernel
def t89866 : CertTree := (.conflictDup 2 4 4 6)
theorem t89866_ok : checkTreeNode 12 85 11 [1,5,10,7,8,9,4,0,2,0,3] [] [] t89866 = true := by
  decide +kernel
def t89865 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t89865_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,4,0,2,0,3] [10] [] t89865 = true := by
  decide +kernel
def t54186 : CertTree := (.advance 9 11 t89904)
theorem t54186_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,4,0,2,7,3] [] [] t54186 = true := by
  dsimp only [t54186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89904_ok]
  decide +kernel
def t54185 : CertTree := (.advance 9 11 t89903)
theorem t54185_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,4,0,2,7,3] [] [] t54185 = true := by
  dsimp only [t54185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89903_ok]
  decide +kernel
def t54184 : CertTree := (.conflictDup 5 7 8 10)
theorem t54184_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,4,0,2,9,3] [] [] t54184 = true := by
  decide +kernel
def t54183 : CertTree := (.conflictDup 5 7 7 9)
theorem t54183_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,4,9,2,0,3] [] [] t54183 = true := by
  decide +kernel
def t54182 : CertTree := (.branch false t89899 [(2,t89900),(7,t89901),(9,t89902)])
theorem t54182_ok : checkTreeNode 12 85 10 [1,5,0,9,8,7,4,0,2,0,3] [] [] t54182 = true := by
  dsimp only [t54182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89899_ok,t89900_ok,t89901_ok,t89902_ok]
  decide +kernel
def t54181 : CertTree := (.conflictDup 0 3 4 6)
theorem t54181_ok : checkTreeNode 12 85 10 [1,5,9,0,8,7,4,0,2,0,3] [] [] t54181 = true := by
  decide +kernel
def t54180 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54180_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,4,0,2,0,3] [9] [] t54180 = true := by
  decide +kernel
def t54179 : CertTree := (.conflictDup 5 7 8 10)
theorem t54179_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,4,0,2,9,3] [] [] t54179 = true := by
  decide +kernel
def t54178 : CertTree := (.conflictDup 5 7 7 9)
theorem t54178_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,4,9,2,0,3] [] [] t54178 = true := by
  decide +kernel
def t54177 : CertTree := (.branch false t89895 [(2,t89896),(7,t89897),(9,t89898)])
theorem t54177_ok : checkTreeNode 12 85 10 [1,5,0,8,9,7,4,0,2,0,3] [] [] t54177 = true := by
  dsimp only [t54177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89895_ok,t89896_ok,t89897_ok,t89898_ok]
  decide +kernel
def t54176 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t54176_ok : checkTreeNode 12 85 10 [1,5,9,8,0,7,4,0,2,0,3] [] [] t54176 = true := by
  decide +kernel
def t54175 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54175_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,4,0,2,0,3] [9] [] t54175 = true := by
  decide +kernel
def t54174 : CertTree := (.conflictDup 0 3 8 11)
theorem t54174_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,4,0,2,9,3] [] [] t54174 = true := by
  decide +kernel
def t54173 : CertTree := (.conflictDup 5 7 7 9)
theorem t54173_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,4,9,2,0,3] [] [] t54173 = true := by
  decide +kernel
def t54172 : CertTree := (.branch false t89891 [(3,t89892),(7,t89893),(9,t89894)])
theorem t54172_ok : checkTreeNode 12 85 10 [1,5,8,0,9,7,4,0,2,0,3] [] [] t54172 = true := by
  dsimp only [t54172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89891_ok,t89892_ok,t89893_ok,t89894_ok]
  decide +kernel
def t54171 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t54171_ok : checkTreeNode 12 85 10 [1,5,8,9,0,7,4,0,2,0,3] [] [] t54171 = true := by
  decide +kernel
def t54170 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t54170_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,4,0,2,0,3] [9] [] t54170 = true := by
  decide +kernel
def t54169 : CertTree := (.conflictDup 7 9 9 11)
theorem t54169_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,4,9,2,8,3] [] [] t54169 = true := by
  decide +kernel
def t54168 : CertTree := (.conflictDup 5 7 8 11)
theorem t54168_ok : checkTreeNode 12 85 10 [1,5,0,0,7,9,4,0,2,8,3] [] [] t54168 = true := by
  decide +kernel
def t54167 : CertTree := (.advance 8 10 t89890)
theorem t54167_ok : checkTreeNode 12 85 10 [1,5,0,9,7,0,4,0,2,8,3] [] [] t54167 = true := by
  dsimp only [t54167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89890_ok]
  decide +kernel
def t54166 : CertTree := (.dual 4 [(1,p 0x992838f18c5162106),(1,p 0x63182108)] [])
theorem t54166_ok : checkTreeNode 12 85 10 [1,5,9,0,7,0,4,0,2,8,3] [] [] t54166 = true := by
  decide +kernel
def t54165 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t54165_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,4,0,2,8,3] [9] [] t54165 = true := by
  decide +kernel
def t54164 : CertTree := (.conflictDup 5 7 9 11)
theorem t54164_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,4,0,2,9,3] [] [] t54164 = true := by
  decide +kernel
def t54163 : CertTree := (.conflictDup 4 6 6 9)
theorem t54163_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,4,9,2,0,3] [] [] t54163 = true := by
  decide +kernel
def t54162 : CertTree := (.branch false t89886 [(2,t89887),(7,t89888),(9,t89889)])
theorem t54162_ok : checkTreeNode 12 85 10 [1,5,0,9,7,8,4,0,2,0,3] [] [] t54162 = true := by
  dsimp only [t54162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89886_ok,t89887_ok,t89888_ok,t89889_ok]
  decide +kernel
def t54161 : CertTree := (.conflictDup 0 3 4 6)
theorem t54161_ok : checkTreeNode 12 85 10 [1,5,9,0,7,8,4,0,2,0,3] [] [] t54161 = true := by
  decide +kernel
def t54160 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t54160_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,4,0,2,0,3] [9] [] t54160 = true := by
  decide +kernel
def t54159 : CertTree := (.branch false t89882 [(2,t89883),(5,t89884),(7,t89885)])
theorem t54159_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,4,0,2,9,3] [] [] t54159 = true := by
  dsimp only [t54159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89882_ok,t89883_ok,t89884_ok,t89885_ok]
  decide +kernel
def t54158 : CertTree := (.conflictDup 3 5 6 9)
theorem t54158_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,4,9,2,0,3] [] [] t54158 = true := by
  decide +kernel
def t54157 : CertTree := (.branch false t89878 [(2,t89879),(7,t89880),(9,t89881)])
theorem t54157_ok : checkTreeNode 12 85 10 [1,5,0,8,7,9,4,0,2,0,3] [] [] t54157 = true := by
  dsimp only [t54157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89878_ok,t89879_ok,t89880_ok,t89881_ok]
  decide +kernel
def t54156 : CertTree := (.conflictDup 0 3 3 5)
theorem t54156_ok : checkTreeNode 12 85 10 [1,5,9,8,7,0,4,0,2,0,3] [] [] t54156 = true := by
  decide +kernel
def t54155 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54155_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,4,0,2,0,3] [9] [] t54155 = true := by
  decide +kernel
def t54154 : CertTree := (.conflictDup 0 3 8 11)
theorem t54154_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,4,0,2,9,3] [] [] t54154 = true := by
  decide +kernel
def t54153 : CertTree := (.conflictDup 1 3 6 8)
theorem t54153_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,4,9,2,0,3] [] [] t54153 = true := by
  decide +kernel
def t54152 : CertTree := (.conflictDup 1 3 5 7)
theorem t54152_ok : checkTreeNode 12 85 10 [1,5,8,0,7,9,4,0,2,0,3] [] [] t54152 = true := by
  decide +kernel
def t54151 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t54151_ok : checkTreeNode 12 85 10 [1,5,8,9,7,0,4,0,2,0,3] [] [] t54151 = true := by
  decide +kernel
def t54150 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t54150_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,4,0,2,0,3] [9] [] t54150 = true := by
  decide +kernel
def t54149 : CertTree := (.conflictDup 7 9 9 11)
theorem t54149_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,4,9,2,8,3] [] [] t54149 = true := by
  decide +kernel
def t54148 : CertTree := (.conflictDup 5 7 8 11)
theorem t54148_ok : checkTreeNode 12 85 10 [1,5,0,7,0,9,4,0,2,8,3] [] [] t54148 = true := by
  decide +kernel
def t54147 : CertTree := (.advance 8 10 t89877)
theorem t54147_ok : checkTreeNode 12 85 10 [1,5,0,7,9,0,4,0,2,8,3] [] [] t54147 = true := by
  dsimp only [t54147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89877_ok]
  decide +kernel
def t54146 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t54146_ok : checkTreeNode 12 85 10 [1,5,9,7,0,0,4,0,2,8,3] [] [] t54146 = true := by
  decide +kernel
def t54145 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t54145_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,4,0,2,8,3] [9] [] t54145 = true := by
  decide +kernel
def t54144 : CertTree := (.conflictDup 5 7 9 11)
theorem t54144_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,4,0,2,9,3] [] [] t54144 = true := by
  decide +kernel
def t54143 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t54143_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,4,9,2,0,3] [] [] t54143 = true := by
  decide +kernel
def t54142 : CertTree := (.branch false t89873 [(2,t89874),(7,t89875),(9,t89876)])
theorem t54142_ok : checkTreeNode 12 85 10 [1,5,0,7,9,8,4,0,2,0,3] [] [] t54142 = true := by
  dsimp only [t54142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89873_ok,t89874_ok,t89875_ok,t89876_ok]
  decide +kernel
def t54141 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t54141_ok : checkTreeNode 12 85 10 [1,5,9,7,0,8,4,0,2,0,3] [] [] t54141 = true := by
  decide +kernel
def t54140 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t54140_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,4,0,2,0,3] [9] [] t54140 = true := by
  decide +kernel
def t54139 : CertTree := (.branch false t89869 [(2,t89870),(5,t89871),(7,t89872)])
theorem t54139_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,4,0,2,9,3] [] [] t54139 = true := by
  dsimp only [t54139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89869_ok,t89870_ok,t89871_ok,t89872_ok]
  decide +kernel
def t54138 : CertTree := (.conflictDup 3 5 6 9)
theorem t54138_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,4,9,2,0,3] [] [] t54138 = true := by
  decide +kernel
def t54137 : CertTree := (.branch false t89865 [(2,t89866),(7,t89867),(9,t89868)])
theorem t54137_ok : checkTreeNode 12 85 10 [1,5,0,7,8,9,4,0,2,0,3] [] [] t54137 = true := by
  dsimp only [t54137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89865_ok,t89866_ok,t89867_ok,t89868_ok]
  decide +kernel
def t54136 : CertTree := (.conflictDup 0 3 3 5)
theorem t54136_ok : checkTreeNode 12 85 10 [1,5,9,7,8,0,4,0,2,0,3] [] [] t54136 = true := by
  decide +kernel
def t54135 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t54135_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,4,0,2,0,3] [9] [] t54135 = true := by
  decide +kernel
def t28877 : CertTree := (.conflictDup 7 9 9 11)
theorem t28877_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,8,2,7,3] [] [] t28877 = true := by
  decide +kernel
def t28876 : CertTree := (.conflictDup 5 7 8 11)
theorem t28876_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,4,0,2,7,3] [] [] t28876 = true := by
  decide +kernel
def t28875 : CertTree := (.advance 8 10 t54186)
theorem t28875_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,4,0,2,7,3] [] [] t28875 = true := by
  dsimp only [t28875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54186_ok]
  decide +kernel
def t28874 : CertTree := (.advance 8 10 t54185)
theorem t28874_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,4,0,2,7,3] [] [] t28874 = true := by
  dsimp only [t28874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54185_ok]
  decide +kernel
def t28873 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t28873_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,4,0,2,7,3] [] [] t28873 = true := by
  decide +kernel
def t28872 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t28872_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,4,0,2,7,3] [8] [] t28872 = true := by
  decide +kernel
def t28871 : CertTree := (.conflictDup 5 7 9 11)
theorem t28871_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,4,0,2,8,3] [] [] t28871 = true := by
  decide +kernel
def t28870 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t28870_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,4,8,2,0,3] [] [] t28870 = true := by
  decide +kernel
def t28869 : CertTree := (.branch false t54180 [(2,t54181),(3,t54182),(7,t54183),(9,t54184)])
theorem t28869_ok : checkTreeNode 12 85 9 [1,5,0,0,8,7,4,0,2,0,3] [] [] t28869 = true := by
  dsimp only [t28869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54180_ok,t54181_ok,t54182_ok,t54183_ok,t54184_ok]
  decide +kernel
def t28868 : CertTree := (.branch false t54175 [(2,t54176),(4,t54177),(7,t54178),(9,t54179)])
theorem t28868_ok : checkTreeNode 12 85 9 [1,5,0,8,0,7,4,0,2,0,3] [] [] t28868 = true := by
  dsimp only [t28868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54175_ok,t54176_ok,t54177_ok,t54178_ok,t54179_ok]
  decide +kernel
def t28867 : CertTree := (.branch false t54170 [(3,t54171),(4,t54172),(7,t54173),(9,t54174)])
theorem t28867_ok : checkTreeNode 12 85 9 [1,5,8,0,0,7,4,0,2,0,3] [] [] t28867 = true := by
  dsimp only [t28867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54170_ok,t54171_ok,t54172_ok,t54173_ok,t54174_ok]
  decide +kernel
def t28866 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t28866_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,4,0,2,0,3] [8] [] t28866 = true := by
  decide +kernel
def t28865 : CertTree := (.branch false t54165 [(2,t54166),(3,t54167),(5,t54168),(7,t54169)])
theorem t28865_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,4,0,2,8,3] [] [] t28865 = true := by
  dsimp only [t28865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54165_ok,t54166_ok,t54167_ok,t54168_ok,t54169_ok]
  decide +kernel
def t28864 : CertTree := (.dual 10000 [(476,p 0x172d4916a40b51ca92628f2c518828c2),(476,p 0x172d4916a40b51c98e628d2c518828c2),(477,p 0x5cb52478c628b1c318818c2)] [])
theorem t28864_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,4,8,2,0,3] [] [] t28864 = true := by
  decide +kernel
def t28863 : CertTree := (.branch false t54160 [(2,t54161),(3,t54162),(7,t54163),(9,t54164)])
theorem t28863_ok : checkTreeNode 12 85 9 [1,5,0,0,7,8,4,0,2,0,3] [] [] t28863 = true := by
  dsimp only [t28863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54160_ok,t54161_ok,t54162_ok,t54163_ok,t54164_ok]
  decide +kernel
def t28862 : CertTree := (.branch false t54155 [(2,t54156),(5,t54157),(7,t54158),(9,t54159)])
theorem t28862_ok : checkTreeNode 12 85 9 [1,5,0,8,7,0,4,0,2,0,3] [] [] t28862 = true := by
  dsimp only [t28862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54155_ok,t54156_ok,t54157_ok,t54158_ok,t54159_ok]
  decide +kernel
def t28861 : CertTree := (.branch false t54150 [(3,t54151),(5,t54152),(7,t54153),(9,t54154)])
theorem t28861_ok : checkTreeNode 12 85 9 [1,5,8,0,7,0,4,0,2,0,3] [] [] t28861 = true := by
  dsimp only [t28861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54150_ok,t54151_ok,t54152_ok,t54153_ok,t54154_ok]
  decide +kernel
def t28860 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t28860_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,4,0,2,0,3] [8] [] t28860 = true := by
  decide +kernel
def t28859 : CertTree := (.branch false t54145 [(2,t54146),(4,t54147),(5,t54148),(7,t54149)])
theorem t28859_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,4,0,2,8,3] [] [] t28859 = true := by
  dsimp only [t28859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54145_ok,t54146_ok,t54147_ok,t54148_ok,t54149_ok]
  decide +kernel
def t28858 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t28858_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,4,8,2,0,3] [] [] t28858 = true := by
  decide +kernel
def t28857 : CertTree := (.branch false t54140 [(2,t54141),(4,t54142),(7,t54143),(9,t54144)])
theorem t28857_ok : checkTreeNode 12 85 9 [1,5,0,7,0,8,4,0,2,0,3] [] [] t28857 = true := by
  dsimp only [t28857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54140_ok,t54141_ok,t54142_ok,t54143_ok,t54144_ok]
  decide +kernel
def t28856 : CertTree := (.branch false t54135 [(2,t54136),(5,t54137),(7,t54138),(9,t54139)])
theorem t28856_ok : checkTreeNode 12 85 9 [1,5,0,7,8,0,4,0,2,0,3] [] [] t28856 = true := by
  dsimp only [t28856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54135_ok,t54136_ok,t54137_ok,t54138_ok,t54139_ok]
  decide +kernel
def t28855 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t28855_ok : checkTreeNode 12 85 9 [1,5,8,7,0,0,4,0,2,0,3] [] [] t28855 = true := by
  decide +kernel
def t28854 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t28854_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,4,0,2,0,3] [8] [] t28854 = true := by
  decide +kernel
def t14606 : CertTree := (.conflictDup 7 9 9 11)
theorem t14606_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,4,7,2,6,3] [] [] t14606 = true := by
  decide +kernel
def t14605 : CertTree := (.conflictDup 5 7 8 11)
theorem t14605_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,4,0,2,6,3] [] [] t14605 = true := by
  decide +kernel
def t14604 : CertTree := (.dual 8 [(1,p 0x54941c78e628b14830e1882),(1,p 0x4c841c78e628b14830e1882)] [])
theorem t14604_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,4,0,2,6,3] [] [] t14604 = true := by
  decide +kernel
def t14603 : CertTree := (.dual 9998 [(342,p 0x5cb41c99e39481ca3162882),(548,p 0x5cb41c89e394814a3122082),(411,p 0x4c941c79a294814a3122082),(754,p 0xf14a50a1082)] [])
theorem t14603_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,4,0,2,6,3] [] [] t14603 = true := by
  decide +kernel
def t14602 : CertTree := (.conflictDup 0 2 8 10)
theorem t14602_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,4,0,2,6,3] [] [] t14602 = true := by
  decide +kernel
def t14601 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t14601_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,4,0,2,6,3] [7] [] t14601 = true := by
  decide +kernel
def t14600 : CertTree := (.conflictDup 5 7 9 11)
theorem t14600_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,4,0,2,7,3] [] [] t14600 = true := by
  decide +kernel
def t14599 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t14599_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,4,7,2,0,3] [] [] t14599 = true := by
  decide +kernel
def t14598 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t14598_ok : checkTreeNode 12 85 8 [1,0,5,0,7,6,4,0,2,0,3] [] [] t14598 = true := by
  decide +kernel
def t14597 : CertTree := (.dual 10002 [(968,p 0x172d492e520e25061e394818a3122082),(215,p 0x172d492a4a0e21061e394818a3122082),(537,p 0x2e5a9214a50e1882)] [])
theorem t14597_ok : checkTreeNode 12 85 8 [1,0,5,7,0,6,4,0,2,0,3] [] [] t14597 = true := by
  decide +kernel
def t14596 : CertTree := (.dual 8 [(1,p 0xb96a49325071e58841842082102),(1,p 0x2e5a924c941c7962106)] [])
theorem t14596_ok : checkTreeNode 12 85 8 [1,7,5,0,0,6,4,0,2,0,3] [] [] t14596 = true := by
  decide +kernel
def t14595 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t14595_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,4,0,2,0,3] [7] [] t14595 = true := by
  decide +kernel
def t14594 : CertTree := (.branch false t28872 [(2,t28873),(3,t28874),(4,t28875),(5,t28876),(7,t28877)])
theorem t14594_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,0,2,7,3] [] [] t14594 = true := by
  dsimp only [t14594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28872_ok,t28873_ok,t28874_ok,t28875_ok,t28876_ok,t28877_ok]
  decide +kernel
def t14593 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t14593_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,7,2,0,3] [] [] t14593 = true := by
  decide +kernel
def t14592 : CertTree := (.branch false t28866 [(2,t28867),(3,t28868),(4,t28869),(7,t28870),(9,t28871)])
theorem t14592_ok : checkTreeNode 12 85 8 [1,5,0,0,0,7,4,0,2,0,3] [] [] t14592 = true := by
  dsimp only [t14592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28866_ok,t28867_ok,t28868_ok,t28869_ok,t28870_ok,t28871_ok]
  decide +kernel
def t14591 : CertTree := (.branch false t28860 [(2,t28861),(3,t28862),(5,t28863),(7,t28864),(9,t28865)])
theorem t14591_ok : checkTreeNode 12 85 8 [1,5,0,0,7,0,4,0,2,0,3] [] [] t14591 = true := by
  dsimp only [t14591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28860_ok,t28861_ok,t28862_ok,t28863_ok,t28864_ok,t28865_ok]
  decide +kernel
def t14590 : CertTree := (.branch false t28854 [(2,t28855),(4,t28856),(5,t28857),(7,t28858),(9,t28859)])
theorem t14590_ok : checkTreeNode 12 85 8 [1,5,0,7,0,0,4,0,2,0,3] [] [] t14590 = true := by
  dsimp only [t14590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28854_ok,t28855_ok,t28856_ok,t28857_ok,t28858_ok,t28859_ok]
  decide +kernel
def t14589 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c79e58841842082102),(1,p 0xb96a49325071e7962106)] [])
theorem t14589_ok : checkTreeNode 12 85 8 [1,5,7,0,0,0,4,0,2,0,3] [] [] t14589 = true := by
  decide +kernel
def t14588 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t14588_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,4,0,2,0,3] [7] [] t14588 = true := by
  decide +kernel
def t6808 : CertTree := (.branch false t14601 [(1,t14602),(3,t14603),(4,t14604),(5,t14605),(7,t14606)])
theorem t6808_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,0,2,6,3] [] [] t6808 = true := by
  dsimp only [t6808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14601_ok,t14602_ok,t14603_ok,t14604_ok,t14605_ok,t14606_ok]
  decide +kernel
def t6807 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t6807_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,6,2,0,3] [] [] t6807 = true := by
  decide +kernel
def t6806 : CertTree := (.branch false t14595 [(1,t14596),(3,t14597),(4,t14598),(7,t14599),(9,t14600)])
theorem t6806_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,4,0,2,0,3] [] [] t6806 = true := by
  dsimp only [t6806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14595_ok,t14596_ok,t14597_ok,t14598_ok,t14599_ok,t14600_ok]
  decide +kernel
def t6805 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c78e628b14830e1882)] [])
theorem t6805_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,4,0,2,0,3] [] [] t6805 = true := by
  decide +kernel
def t6804 : CertTree := (.dual 10000 [(568,p 0x2e5a925cb41ca9e39481ca3162882),(341,p 0x2e5a925c941c89e314814a3122082),(341,p 0x2e5a924c941c79a294814a3122082),(341,p 0xb96a48f14a50e1882)] [])
theorem t6804_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,4,0,2,0,3] [] [] t6804 = true := by
  decide +kernel
def t6803 : CertTree := (.dual 10001 [(68,p 0x2e5a925cb41c99e58a41842082102),(405,p 0x2e5a924c941c89e58a41842082102),(608,p 0x2e5a924c941c79e58a41842082102),(811,p 0xb96a49325071e7962106),(405,p 0xb96a49325071e7922106),(135,p 0x172d491e5922106)] [])
theorem t6803_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,4,0,2,0,3] [] [] t6803 = true := by
  decide +kernel
def t6802 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t6802_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,4,0,2,0,3] [6] [] t6802 = true := by
  decide +kernel
def t6801 : CertTree := (.branch false t14588 [(2,t14589),(3,t14590),(4,t14591),(5,t14592),(7,t14593),(9,t14594)])
theorem t6801_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,4,0,2,0,3] [] [] t6801 = true := by
  dsimp only [t6801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14588_ok,t14589_ok,t14590_ok,t14591_ok,t14592_ok,t14593_ok,t14594_ok]
  decide +kernel
def t2557 : CertTree := (.branch false t6802 [(1,t6803),(3,t6804),(4,t6805),(5,t6806),(7,t6807),(9,t6808)])
theorem t2557_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,4,0,2,0,3] [] [] t2557 = true := by
  dsimp only [t2557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6802_ok,t6803_ok,t6804_ok,t6805_ok,t6806_ok,t6807_ok,t6808_ok]
  decide +kernel
def t2556 : CertTree := (.advance 0 2 t6801)
theorem t2556_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,4,0,2,0,3] [] [] t2556 = true := by
  dsimp only [t2556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6801_ok]
  decide +kernel
end Pure12L85
