import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218240 : CertTree := (.conflictDup 2 4 7 9)
theorem t218240_ok : checkTreeNode 11 72 14 [2,7,13,1,3,12,10,8,6,5] [] [] t218240 = true := by
  decide +kernel
def t218239 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218239_ok : checkTreeNode 11 72 14 [2,7,0,1,3,12,10,8,6,5] [13] [] t218239 = true := by
  decide +kernel
def t204042 : CertTree := (.conflictDup 3 6 6 8)
theorem t204042_ok : checkTreeNode 11 72 13 [2,8,0,1,3,12,9,7,6,5] [] [] t204042 = true := by
  decide +kernel
def t204041 : CertTree := (.conflictDup 2 4 7 9)
theorem t204041_ok : checkTreeNode 11 72 13 [2,8,12,1,3,0,9,7,6,5] [] [] t204041 = true := by
  decide +kernel
def t204040 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204040_ok : checkTreeNode 11 72 13 [2,8,0,1,3,0,9,7,6,5] [12] [] t204040 = true := by
  decide +kernel
def t204039 : CertTree := (.branch false t218239 [(2,t218240)])
theorem t204039_ok : checkTreeNode 11 72 13 [2,7,0,1,3,12,10,8,6,5] [] [] t204039 = true := by
  dsimp only [t204039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218239_ok,t218240_ok]
  decide +kernel
def t204038 : CertTree := (.conflictDup 1 3 7 10)
theorem t204038_ok : checkTreeNode 11 72 13 [2,7,12,1,3,0,10,8,6,5] [] [] t204038 = true := by
  decide +kernel
def t204037 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204037_ok : checkTreeNode 11 72 13 [2,7,0,1,3,0,10,8,6,5] [12] [] t204037 = true := by
  decide +kernel
def t204036 : CertTree := (.conflictDup 3 6 7 9)
theorem t204036_ok : checkTreeNode 11 72 13 [2,7,0,1,3,12,8,10,6,5] [] [] t204036 = true := by
  decide +kernel
def t204035 : CertTree := (.conflictDup 0 3 7 10)
theorem t204035_ok : checkTreeNode 11 72 13 [2,7,12,1,3,0,8,10,6,5] [] [] t204035 = true := by
  decide +kernel
def t204034 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204034_ok : checkTreeNode 11 72 13 [2,7,0,1,3,0,8,10,6,5] [12] [] t204034 = true := by
  decide +kernel
def t204033 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t204033_ok : checkTreeNode 11 72 13 [2,7,0,1,3,12,10,8,5,6] [] [] t204033 = true := by
  decide +kernel
def t204032 : CertTree := (.conflictDup 1 3 7 10)
theorem t204032_ok : checkTreeNode 11 72 13 [2,7,12,1,3,0,10,8,5,6] [] [] t204032 = true := by
  decide +kernel
def t204031 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204031_ok : checkTreeNode 11 72 13 [2,7,0,1,3,0,10,8,5,6] [12] [] t204031 = true := by
  decide +kernel
def t178403 : CertTree := (.branch false t204040 [(2,t204041),(5,t204042)])
theorem t178403_ok : checkTreeNode 11 72 12 [2,8,0,1,3,0,9,7,6,5] [] [] t178403 = true := by
  dsimp only [t178403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204040_ok,t204041_ok,t204042_ok]
  decide +kernel
def t178402 : CertTree := (.branch false t204037 [(2,t204038),(5,t204039)])
theorem t178402_ok : checkTreeNode 11 72 12 [2,7,0,1,3,0,10,8,6,5] [] [] t178402 = true := by
  dsimp only [t178402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204037_ok,t204038_ok,t204039_ok]
  decide +kernel
def t178401 : CertTree := (.branch false t204034 [(2,t204035),(5,t204036)])
theorem t178401_ok : checkTreeNode 11 72 12 [2,7,0,1,3,0,8,10,6,5] [] [] t178401 = true := by
  dsimp only [t178401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204034_ok,t204035_ok,t204036_ok]
  decide +kernel
def t178400 : CertTree := (.branch false t204031 [(2,t204032),(5,t204033)])
theorem t178400_ok : checkTreeNode 11 72 12 [2,7,0,1,3,0,10,8,5,6] [] [] t178400 = true := by
  dsimp only [t178400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204031_ok,t204032_ok,t204033_ok]
  decide +kernel
def t144498 : CertTree := (.advance 8 10 t178403)
theorem t144498_ok : checkTreeNode 11 72 11 [2,8,0,1,3,0,9,7,6,5] [] [] t144498 = true := by
  dsimp only [t144498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178403_ok]
  decide +kernel
def t144497 : CertTree := (.advance 8 10 t178402)
theorem t144497_ok : checkTreeNode 11 72 11 [2,7,0,1,3,0,10,8,6,5] [] [] t144497 = true := by
  dsimp only [t144497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178402_ok]
  decide +kernel
def t144496 : CertTree := (.conflictDup 3 6 7 9)
theorem t144496_ok : checkTreeNode 11 72 11 [2,7,0,1,3,10,0,8,6,5] [] [] t144496 = true := by
  decide +kernel
def t144495 : CertTree := (.conflictDup 2 4 8 10)
theorem t144495_ok : checkTreeNode 11 72 11 [2,7,10,1,3,0,0,8,6,5] [] [] t144495 = true := by
  decide +kernel
def t144494 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144494_ok : checkTreeNode 11 72 11 [2,7,0,1,3,0,0,8,6,5] [10] [] t144494 = true := by
  decide +kernel
def t144493 : CertTree := (.advance 8 10 t178401)
theorem t144493_ok : checkTreeNode 11 72 11 [2,7,0,1,3,0,8,10,6,5] [] [] t144493 = true := by
  dsimp only [t144493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178401_ok]
  decide +kernel
def t144492 : CertTree := (.dual 10 [(1,p 0x152907128308414420834518828c2)] [])
theorem t144492_ok : checkTreeNode 11 72 11 [2,7,0,1,3,10,8,0,6,5] [] [] t144492 = true := by
  decide +kernel
def t144491 : CertTree := (.conflictDup 2 4 8 10)
theorem t144491_ok : checkTreeNode 11 72 11 [2,7,10,1,3,0,8,0,6,5] [] [] t144491 = true := by
  decide +kernel
def t144490 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144490_ok : checkTreeNode 11 72 11 [2,7,0,1,3,0,8,0,6,5] [10] [] t144490 = true := by
  decide +kernel
def t144489 : CertTree := (.advance 8 10 t178400)
theorem t144489_ok : checkTreeNode 11 72 11 [2,7,0,1,3,0,10,8,5,6] [] [] t144489 = true := by
  dsimp only [t144489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178400_ok]
  decide +kernel
def t144488 : CertTree := (.conflictDup 4 6 7 9)
theorem t144488_ok : checkTreeNode 11 72 11 [2,7,0,1,3,10,0,8,5,6] [] [] t144488 = true := by
  decide +kernel
def t144487 : CertTree := (.conflictDup 2 4 8 10)
theorem t144487_ok : checkTreeNode 11 72 11 [2,7,10,1,3,0,0,8,5,6] [] [] t144487 = true := by
  decide +kernel
def t144486 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t144486_ok : checkTreeNode 11 72 11 [2,7,0,1,3,0,0,8,5,6] [10] [] t144486 = true := by
  decide +kernel
def t105206 : CertTree := (.advance 0 2 t144498)
theorem t105206_ok : checkTreeNode 11 72 10 [2,8,0,1,3,0,9,7,6,5] [] [] t105206 = true := by
  dsimp only [t105206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144498_ok]
  decide +kernel
def t105205 : CertTree := (.conflictDup 3 6 7 9)
theorem t105205_ok : checkTreeNode 11 72 10 [2,8,0,1,3,9,0,7,6,5] [] [] t105205 = true := by
  decide +kernel
def t105204 : CertTree := (.conflictDup 1 4 7 10)
theorem t105204_ok : checkTreeNode 11 72 10 [2,8,9,1,3,0,0,7,6,5] [] [] t105204 = true := by
  decide +kernel
def t105203 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105203_ok : checkTreeNode 11 72 10 [2,8,0,1,3,0,0,7,6,5] [9] [] t105203 = true := by
  decide +kernel
def t105202 : CertTree := (.branch false t144494 [(2,t144495),(5,t144496),(6,t144497)])
theorem t105202_ok : checkTreeNode 11 72 10 [2,7,0,1,3,0,0,8,6,5] [] [] t105202 = true := by
  dsimp only [t105202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144494_ok,t144495_ok,t144496_ok,t144497_ok]
  decide +kernel
def t105201 : CertTree := (.branch false t144490 [(2,t144491),(5,t144492),(7,t144493)])
theorem t105201_ok : checkTreeNode 11 72 10 [2,7,0,1,3,0,8,0,6,5] [] [] t105201 = true := by
  dsimp only [t105201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144490_ok,t144491_ok,t144492_ok,t144493_ok]
  decide +kernel
def t105200 : CertTree := (.branch false t144486 [(2,t144487),(5,t144488),(6,t144489)])
theorem t105200_ok : checkTreeNode 11 72 10 [2,7,0,1,3,0,0,8,5,6] [] [] t105200 = true := by
  dsimp only [t105200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144486_ok,t144487_ok,t144488_ok,t144489_ok]
  decide +kernel
def t66153 : CertTree := (.dual 10003 [(769,p 0x99062883106962882),(257,p 0x78e62873105962882)] [])
theorem t66153_ok : checkTreeNode 11 72 9 [2,0,0,1,3,0,8,7,6,5] [] [] t66153 = true := by
  decide +kernel
def t66152 : CertTree := (.conflictDup 4 6 8 10)
theorem t66152_ok : checkTreeNode 11 72 9 [2,0,0,1,3,8,0,7,6,5] [] [] t66152 = true := by
  decide +kernel
def t66151 : CertTree := (.dual 9998 [(714,p 0x15548314398818c3162882),(2143,p 0xf18c60a1082)] [])
theorem t66151_ok : checkTreeNode 11 72 9 [2,0,8,1,3,0,0,7,6,5] [] [] t66151 = true := by
  decide +kernel
def t66150 : CertTree := (.branch false t105203 [(2,t105204),(5,t105205),(6,t105206)])
theorem t66150_ok : checkTreeNode 11 72 9 [2,8,0,1,3,0,0,7,6,5] [] [] t66150 = true := by
  dsimp only [t66150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105203_ok,t105204_ok,t105205_ok,t105206_ok]
  decide +kernel
def t66149 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t66149_ok : checkTreeNode 11 72 9 [2,0,0,1,3,0,0,7,6,5] [8] [] t66149 = true := by
  decide +kernel
def t66148 : CertTree := (.advance 0 2 t105202)
theorem t66148_ok : checkTreeNode 11 72 9 [2,7,0,1,3,0,0,8,6,5] [] [] t66148 = true := by
  dsimp only [t66148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105202_ok]
  decide +kernel
def t66147 : CertTree := (.advance 0 2 t105201)
theorem t66147_ok : checkTreeNode 11 72 9 [2,7,0,1,3,0,8,0,6,5] [] [] t66147 = true := by
  dsimp only [t66147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105201_ok]
  decide +kernel
def t66146 : CertTree := (.conflictDup 4 6 8 10)
theorem t66146_ok : checkTreeNode 11 72 9 [2,7,0,1,3,8,0,0,6,5] [] [] t66146 = true := by
  decide +kernel
def t66145 : CertTree := (.conflictDup 0 2 2 4)
theorem t66145_ok : checkTreeNode 11 72 9 [2,7,8,1,3,0,0,0,6,5] [] [] t66145 = true := by
  decide +kernel
def t66144 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t66144_ok : checkTreeNode 11 72 9 [2,7,0,1,3,0,0,0,6,5] [8] [] t66144 = true := by
  decide +kernel
def t66143 : CertTree := (.advance 0 2 t105200)
theorem t66143_ok : checkTreeNode 11 72 9 [2,7,0,1,3,0,0,8,5,6] [] [] t66143 = true := by
  dsimp only [t66143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105200_ok]
  decide +kernel
def t66142 : CertTree := (.dual 40 [(3,p 0x2a520e4c8314418834518828c2),(1,p 0x2a520e3c7314398834518828c2),(4,p 0x4210)] [])
theorem t66142_ok : checkTreeNode 11 72 9 [2,7,0,1,3,0,8,0,5,6] [] [] t66142 = true := by
  decide +kernel
def t66141 : CertTree := (.conflictDup 4 6 8 10)
theorem t66141_ok : checkTreeNode 11 72 9 [2,7,0,1,3,8,0,0,5,6] [] [] t66141 = true := by
  decide +kernel
def t66140 : CertTree := (.conflictDup 0 2 2 4)
theorem t66140_ok : checkTreeNode 11 72 9 [2,7,8,1,3,0,0,0,5,6] [] [] t66140 = true := by
  decide +kernel
def t66139 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t66139_ok : checkTreeNode 11 72 9 [2,7,0,1,3,0,0,0,5,6] [8] [] t66139 = true := by
  decide +kernel
def t34969 : CertTree := (.branch false t66149 [(1,t66150),(2,t66151),(5,t66152),(6,t66153)])
theorem t34969_ok : checkTreeNode 11 72 8 [2,0,0,1,3,0,0,7,6,5] [] [] t34969 = true := by
  dsimp only [t34969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66149_ok,t66150_ok,t66151_ok,t66152_ok,t66153_ok]
  decide +kernel
def t34968 : CertTree := (.dual 4999 [(345,p 0x54a41c99062883106962882),(172,p 0x54a41c88e62873105962882),(345,p 0x84201084)] [])
theorem t34968_ok : checkTreeNode 11 72 8 [2,0,0,1,3,0,7,0,6,5] [] [] t34968 = true := by
  decide +kernel
def t34967 : CertTree := (.conflictDup 3 6 8 10)
theorem t34967_ok : checkTreeNode 11 72 8 [2,0,0,1,3,7,0,0,6,5] [] [] t34967 = true := by
  decide +kernel
def t34966 : CertTree := (.conflictDup 2 5 8 10)
theorem t34966_ok : checkTreeNode 11 72 8 [2,0,7,1,3,0,0,0,6,5] [] [] t34966 = true := by
  decide +kernel
def t34965 : CertTree := (.branch false t66144 [(2,t66145),(5,t66146),(6,t66147),(7,t66148)])
theorem t34965_ok : checkTreeNode 11 72 8 [2,7,0,1,3,0,0,0,6,5] [] [] t34965 = true := by
  dsimp only [t34965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66144_ok,t66145_ok,t66146_ok,t66147_ok,t66148_ok]
  decide +kernel
def t34964 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t34964_ok : checkTreeNode 11 72 8 [2,0,0,1,3,0,0,0,6,5] [7] [] t34964 = true := by
  decide +kernel
def t34963 : CertTree := (.dual 9999 [(725,p 0x2a99062883106962882),(145,p 0x2a88e62873106962882),(144,p 0x2678e62873105962882)] [])
theorem t34963_ok : checkTreeNode 11 72 8 [2,0,0,1,3,0,0,7,5,6] [] [] t34963 = true := by
  decide +kernel
def t34962 : CertTree := (.dual 40 [(3,p 0x54a41c99062883106962882),(1,p 0x54a41c78e62873106962882),(4,p 0x84201084)] [])
theorem t34962_ok : checkTreeNode 11 72 8 [2,0,0,1,3,0,7,0,5,6] [] [] t34962 = true := by
  decide +kernel
def t34961 : CertTree := (.conflictDup 3 6 8 10)
theorem t34961_ok : checkTreeNode 11 72 8 [2,0,0,1,3,7,0,0,5,6] [] [] t34961 = true := by
  decide +kernel
def t34960 : CertTree := (.conflictDup 2 5 8 10)
theorem t34960_ok : checkTreeNode 11 72 8 [2,0,7,1,3,0,0,0,5,6] [] [] t34960 = true := by
  decide +kernel
def t34959 : CertTree := (.branch false t66139 [(2,t66140),(5,t66141),(6,t66142),(7,t66143)])
theorem t34959_ok : checkTreeNode 11 72 8 [2,7,0,1,3,0,0,0,5,6] [] [] t34959 = true := by
  dsimp only [t34959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66139_ok,t66140_ok,t66141_ok,t66142_ok,t66143_ok]
  decide +kernel
def t34958 : CertTree := (.dual 30 [(1,p 0xaaaa9062873106962882),(2,p 0xaaa88e62863105922082),(2,p 0x54f3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t34958_ok : checkTreeNode 11 72 8 [2,0,0,1,3,0,0,0,5,6] [7] [] t34958 = true := by
  decide +kernel
def t15575 : CertTree := (.branch false t34964 [(1,t34965),(2,t34966),(5,t34967),(6,t34968),(7,t34969)])
theorem t15575_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,0,0,6,5] [] [] t15575 = true := by
  dsimp only [t15575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34964_ok,t34965_ok,t34966_ok,t34967_ok,t34968_ok,t34969_ok]
  decide +kernel
def t15574 : CertTree := (.dual 10001 [(667,p 0x1529282a99062883106962882),(333,p 0x1529282a88e62873106962882),(2000,p 0x94a41084)] [])
theorem t15574_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,0,6,0,5] [] [] t15574 = true := by
  decide +kernel
def t15573 : CertTree := (.dual 9998 [(690,p 0x1554a41c99062883106962882),(344,p 0x1554a41c88e62873105962882),(690,p 0x1321080a1082),(345,p 0x94a41084)] [])
theorem t15573_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,6,0,0,5] [] [] t15573 = true := by
  decide +kernel
def t15572 : CertTree := (.dual 50 [(2,p 0x1555528e612728939069a2882),(1,p 0x1555520e60e72873906962882),(2,p 0x155551ce60e72873905962882),(3,p 0x5484201084),(2,p 0x4c84201084),(3,p 0x94a41084)] [])
theorem t15572_ok : checkTreeNode 11 72 7 [2,0,0,1,3,6,0,0,0,5] [] [] t15572 = true := by
  decide +kernel
def t15571 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t15571_ok : checkTreeNode 11 72 7 [2,0,6,1,3,0,0,0,0,5] [] [] t15571 = true := by
  decide +kernel
def t15570 : CertTree := (.dual 10 [(1,p 0x15555448314418834518828c2),(1,p 0x264210)] [])
theorem t15570_ok : checkTreeNode 11 72 7 [2,6,0,1,3,0,0,0,0,5] [] [] t15570 = true := by
  decide +kernel
def t15569 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t15569_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,0,0,0,5] [6] [] t15569 = true := by
  decide +kernel
def t15568 : CertTree := (.branch false t34958 [(1,t34959),(2,t34960),(5,t34961),(6,t34962),(7,t34963)])
theorem t15568_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,0,0,5,6] [] [] t15568 = true := by
  dsimp only [t15568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34958_ok,t34959_ok,t34960_ok,t34961_ok,t34962_ok,t34963_ok]
  decide +kernel
def t15567 : CertTree := (.dual 50 [(2,p 0x2a529229482aa92628931069a2882),(1,p 0x2a529229482a88e62873106962882),(2,p 0x2a529229482a78e62873105962882),(3,p 0x54a5241084),(5,p 0xa5281084),(17,p 0x5294)] [])
theorem t15567_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,0,6,5,0] [] [] t15567 = true := by
  decide +kernel
def t15566 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e62873105962082),(666,p 0x2a529254a41c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t15566_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,6,0,5,0] [] [] t15566 = true := by
  decide +kernel
def t15565 : CertTree := (.dual 50 [(2,p 0x2a529255528e612728939069a2882),(1,p 0x2a529255520e60e72873906962882),(2,p 0x2a52925551ce60e72873905962882),(3,p 0xa94a4884201084),(2,p 0x14a5084201084),(3,p 0xa5281084),(17,p 0x5294)] [])
theorem t15565_ok : checkTreeNode 11 72 7 [2,0,0,1,3,6,0,0,5,0] [] [] t15565 = true := by
  decide +kernel
def t15564 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t15564_ok : checkTreeNode 11 72 7 [2,0,6,1,3,0,0,0,5,0] [] [] t15564 = true := by
  decide +kernel
def t15563 : CertTree := (.dual 10002 [(370,p 0x2a52925554c8314418834618830c2),(618,p 0x2a529255544731439882c518828c2),(61,p 0x2a52924cf3463143188),(247,p 0x54a52499e318c),(432,p 0x54a52489e318c),(247,p 0x1529492239ce),(62,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t15563_ok : checkTreeNode 11 72 7 [2,6,0,1,3,0,0,0,5,0] [] [] t15563 = true := by
  decide +kernel
def t15562 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873106962882),(2,p 0x54a524aaa88e62863105922082),(2,p 0x2a529254f3c631438e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t15562_ok : checkTreeNode 11 72 7 [2,0,0,1,3,0,0,0,5,0] [6] [] t15562 = true := by
  decide +kernel
def t5319 : CertTree := (.branch false t15569 [(1,t15570),(2,t15571),(5,t15572),(6,t15573),(7,t15574),(8,t15575)])
theorem t5319_ok : checkTreeNode 11 72 6 [2,0,0,1,3,0,0,0,0,5] [] [] t5319 = true := by
  dsimp only [t5319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15569_ok,t15570_ok,t15571_ok,t15572_ok,t15573_ok,t15574_ok,t15575_ok]
  decide +kernel
def t5318 : CertTree := (.branch false t15562 [(1,t15563),(2,t15564),(5,t15565),(6,t15566),(7,t15567),(9,t15568)])
theorem t5318_ok : checkTreeNode 11 72 6 [2,0,0,1,3,0,0,0,5,0] [] [] t5318 = true := by
  dsimp only [t5318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15562_ok,t15563_ok,t15564_ok,t15565_ok,t15566_ok,t15567_ok,t15568_ok]
  decide +kernel
def t5317 : CertTree := (.dual 9998 [(816,p 0x55529282a99062883106962882),(102,p 0x55529282a88e62873105962882),(102,p 0x55529282268c62863105962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5317_ok : checkTreeNode 11 72 6 [2,0,0,1,3,0,0,5,0,0] [] [] t5317 = true := by
  decide +kernel
def t5316 : CertTree := (.dual 50 [(2,p 0x55554a41ca92628931069a2882),(1,p 0x55554a41c88e62873106962882),(2,p 0x55554a41c78e62873105962882),(3,p 0x155484201084),(2,p 0x154c84201084),(3,p 0x5494a41084),(17,p 0x5294)] [])
theorem t5316_ok : checkTreeNode 11 72 6 [2,0,0,1,3,0,5,0,0,0] [] [] t5316 = true := by
  decide +kernel
def t5315 : CertTree := (.dual 50 [(2,p 0x55555528e612728939069a2882),(1,p 0x55555520e60e72873906962882),(2,p 0x5555551ce60e72873905962882),(3,p 0x155484201084),(2,p 0x154c84201084),(3,p 0x5494a41084),(17,p 0x5294)] [])
theorem t5315_ok : checkTreeNode 11 72 6 [2,0,0,1,3,5,0,0,0,0] [] [] t5315 = true := by
  decide +kernel
def t5314 : CertTree := (.dual 10000 [(263,p 0x5555554c731439881cc3162882),(921,p 0x555555446314318818c3122082),(132,p 0x5555533c6314318818c3122082),(263,p 0x5554d11cc6122082),(526,p 0x1525291e318c),(132,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t5314_ok : checkTreeNode 11 72 6 [2,0,5,1,3,0,0,0,0,0] [] [] t5314 = true := by
  decide +kernel
def t5313 : CertTree := (.dual 10000 [(909,p 0x555555448314398834618828c2),(909,p 0xaa689e318c),(909,p 0x2a9a239ce),(909,p 0xaa64210),(1819,p 0x2a4a52)] [])
theorem t5313_ok : checkTreeNode 11 72 6 [2,5,0,1,3,0,0,0,0,0] [] [] t5313 = true := by
  decide +kernel
def t5312 : CertTree := (.dual 30 [(1,p 0xaaaaaaa9062873106962882),(2,p 0xaaaaaa88e62863105922082),(2,p 0x55554f3c631438e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t5312_ok : checkTreeNode 11 72 6 [2,0,0,1,3,0,0,0,0,0] [5] [] t5312 = true := by
  decide +kernel
def t1417 : CertTree := (.branch false t5312 [(1,t5313),(2,t5314),(5,t5315),(6,t5316),(7,t5317),(8,t5318),(9,t5319)])
theorem t1417_ok : checkTreeNode 11 72 5 [2,0,0,1,3,0,0,0,0,0] [] [] t1417 = true := by
  dsimp only [t1417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5312_ok,t5313_ok,t5314_ok,t5315_ok,t5316_ok,t5317_ok,t5318_ok,t5319_ok]
  decide +kernel
def t269 : CertTree := (.dual 10002 [(370,p 0xaaaaaa990628831068c310d),(618,p 0xaaaaaa88e628731058a310b),(61,p 0x155533cd18c50c6205),(247,p 0x2aaa678c6305),(432,p 0x2aaa278c6305),(247,p 0xaaa88e7385),(62,p 0x2aa908405),(617,p 0x2a9908405),(679,p 0xa929485)] [])
theorem t269_ok : checkTreeNode 11 72 4 [0,2,0,1,3,0,0,0,0,0] [] [] t269 = true := by
  decide +kernel
def t268 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394818a30a510b),(2,p 0x55555544f18a40a5189),(2,p 0x2aaaa79e68a5207),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t268_ok : checkTreeNode 11 72 4 [0,2,3,1,0,0,0,0,0,0] [] [] t268 = true := by
  decide +kernel
def t266 : CertTree := (.dual 30 [(1,p 0x1555555544729068a310b),(2,p 0x155555513c62905883109),(2,p 0x155553cf3452903863107),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t266_ok : checkTreeNode 11 72 4 [0,2,0,1,0,0,0,0,0,0] [3] [] t266 = true := by
  decide +kernel
def t260 : CertTree := (.advance 3 5 t1417)
theorem t260_ok : checkTreeNode 11 72 4 [2,0,0,1,3,0,0,0,0,0] [] [] t260 = true := by
  dsimp only [t260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1417_ok]
  decide +kernel
end Pure11L72
