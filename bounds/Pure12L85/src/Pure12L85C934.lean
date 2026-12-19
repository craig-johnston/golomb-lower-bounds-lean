import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208735 : CertTree := (.conflictDup 2 4 7 10)
theorem t208735_ok : checkTreeNode 12 85 16 [1,3,9,14,11,8,10,6,15,2,5] [] [] t208735 = true := by
  decide +kernel
def t208734 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208734_ok : checkTreeNode 12 85 16 [1,3,9,14,11,8,10,6,0,2,5] [15] [] t208734 = true := by
  decide +kernel
def t208733 : CertTree := (.conflictDup 1 4 7 11)
theorem t208733_ok : checkTreeNode 12 85 16 [1,3,9,15,10,8,11,6,14,2,5] [] [] t208733 = true := by
  decide +kernel
def t208732 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t208732_ok : checkTreeNode 12 85 16 [1,3,9,0,10,8,11,6,14,2,5] [15] [] t208732 = true := by
  decide +kernel
def t208731 : CertTree := (.conflictDup 6 8 8 10)
theorem t208731_ok : checkTreeNode 12 85 16 [1,3,9,14,10,8,11,6,15,2,5] [] [] t208731 = true := by
  decide +kernel
def t208730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t208730_ok : checkTreeNode 12 85 16 [1,3,9,14,10,8,11,6,0,2,5] [15] [] t208730 = true := by
  decide +kernel
def t203555 : CertTree := (.conflictDup 4 6 7 10)
theorem t203555_ok : checkTreeNode 12 85 15 [1,6,0,4,8,14,10,9,11,2,3] [] [] t203555 = true := by
  decide +kernel
def t203554 : CertTree := (.conflictDup 0 4 7 11)
theorem t203554_ok : checkTreeNode 12 85 15 [1,6,14,4,8,0,10,9,11,2,3] [] [] t203554 = true := by
  decide +kernel
def t203553 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203553_ok : checkTreeNode 12 85 15 [1,6,0,4,8,0,10,9,11,2,3] [14] [] t203553 = true := by
  decide +kernel
def t203552 : CertTree := (.conflictDup 3 6 7 11)
theorem t203552_ok : checkTreeNode 12 85 15 [1,6,0,4,8,14,9,10,11,2,3] [] [] t203552 = true := by
  decide +kernel
def t203551 : CertTree := (.conflictDup 2 5 7 11)
theorem t203551_ok : checkTreeNode 12 85 15 [1,6,14,4,8,0,9,10,11,2,3] [] [] t203551 = true := by
  decide +kernel
def t203550 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203550_ok : checkTreeNode 12 85 15 [1,6,0,4,8,0,9,10,11,2,3] [14] [] t203550 = true := by
  decide +kernel
def t203549 : CertTree := (.conflictDup 4 7 7 10)
theorem t203549_ok : checkTreeNode 12 85 15 [1,6,0,4,8,10,9,14,11,2,3] [] [] t203549 = true := by
  decide +kernel
def t203548 : CertTree := (.conflictDup 2 4 4 6)
theorem t203548_ok : checkTreeNode 12 85 15 [1,6,14,4,8,10,9,0,11,2,3] [] [] t203548 = true := by
  decide +kernel
def t203547 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203547_ok : checkTreeNode 12 85 15 [1,6,0,4,8,10,9,0,11,2,3] [14] [] t203547 = true := by
  decide +kernel
def t203546 : CertTree := (.conflictDup 4 7 7 10)
theorem t203546_ok : checkTreeNode 12 85 15 [1,6,0,4,8,9,10,14,11,2,3] [] [] t203546 = true := by
  decide +kernel
def t203545 : CertTree := (.conflictDup 0 3 3 6)
theorem t203545_ok : checkTreeNode 12 85 15 [1,6,14,4,8,9,10,0,11,2,3] [] [] t203545 = true := by
  decide +kernel
def t203544 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203544_ok : checkTreeNode 12 85 15 [1,6,0,4,8,9,10,0,11,2,3] [14] [] t203544 = true := by
  decide +kernel
def t203221 : CertTree := (.conflictDup 6 8 8 10)
theorem t203221_ok : checkTreeNode 12 85 15 [1,3,9,0,11,8,10,6,14,2,5] [] [] t203221 = true := by
  decide +kernel
def t203220 : CertTree := (.branch false t208734 [(8,t208735)])
theorem t203220_ok : checkTreeNode 12 85 15 [1,3,9,14,11,8,10,6,0,2,5] [] [] t203220 = true := by
  dsimp only [t203220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208734_ok,t208735_ok]
  decide +kernel
def t203219 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203219_ok : checkTreeNode 12 85 15 [1,3,9,0,11,8,10,6,0,2,5] [14] [] t203219 = true := by
  decide +kernel
def t203218 : CertTree := (.branch false t208732 [(3,t208733)])
theorem t203218_ok : checkTreeNode 12 85 15 [1,3,9,0,10,8,11,6,14,2,5] [] [] t203218 = true := by
  dsimp only [t203218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208732_ok,t208733_ok]
  decide +kernel
def t203217 : CertTree := (.branch false t208730 [(8,t208731)])
theorem t203217_ok : checkTreeNode 12 85 15 [1,3,9,14,10,8,11,6,0,2,5] [] [] t203217 = true := by
  dsimp only [t203217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208730_ok,t208731_ok]
  decide +kernel
def t203216 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203216_ok : checkTreeNode 12 85 15 [1,3,9,0,10,8,11,6,0,2,5] [14] [] t203216 = true := by
  decide +kernel
def t203215 : CertTree := (.conflictDup 3 5 8 11)
theorem t203215_ok : checkTreeNode 12 85 15 [1,3,9,11,10,8,0,6,14,2,5] [] [] t203215 = true := by
  decide +kernel
def t203214 : CertTree := (.conflictDup 2 4 6 8)
theorem t203214_ok : checkTreeNode 12 85 15 [1,3,9,11,10,8,14,6,0,2,5] [] [] t203214 = true := by
  decide +kernel
def t203213 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t203213_ok : checkTreeNode 12 85 15 [1,3,9,11,10,8,0,6,0,2,5] [14] [] t203213 = true := by
  decide +kernel
def t191054 : CertTree := (.branch false t203553 [(2,t203554),(5,t203555)])
theorem t191054_ok : checkTreeNode 12 85 14 [1,6,0,4,8,0,10,9,11,2,3] [] [] t191054 = true := by
  dsimp only [t191054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203553_ok,t203554_ok,t203555_ok]
  decide +kernel
def t191053 : CertTree := (.conflictDup 4 6 8 11)
theorem t191053_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,11,9,13,2,3] [] [] t191053 = true := by
  decide +kernel
def t191052 : CertTree := (.conflictDup 0 3 6 8)
theorem t191052_ok : checkTreeNode 12 85 14 [1,6,13,4,8,10,11,9,0,2,3] [] [] t191052 = true := by
  decide +kernel
def t191051 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191051_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,11,9,0,2,3] [13] [] t191051 = true := by
  decide +kernel
def t191050 : CertTree := (.branch false t203550 [(2,t203551),(5,t203552)])
theorem t191050_ok : checkTreeNode 12 85 14 [1,6,0,4,8,0,9,10,11,2,3] [] [] t191050 = true := by
  dsimp only [t191050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203550_ok,t203551_ok,t203552_ok]
  decide +kernel
def t191049 : CertTree := (.conflictDup 0 3 8 11)
theorem t191049_ok : checkTreeNode 12 85 14 [1,6,11,4,8,0,9,10,13,2,3] [] [] t191049 = true := by
  decide +kernel
def t191048 : CertTree := (.conflictDup 0 4 5 7)
theorem t191048_ok : checkTreeNode 12 85 14 [1,6,11,4,8,13,9,10,0,2,3] [] [] t191048 = true := by
  decide +kernel
def t191047 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t191047_ok : checkTreeNode 12 85 14 [1,6,11,4,8,0,9,10,0,2,3] [13] [] t191047 = true := by
  decide +kernel
def t191046 : CertTree := (.branch false t203547 [(2,t203548),(7,t203549)])
theorem t191046_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,0,11,2,3] [] [] t191046 = true := by
  dsimp only [t191046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203547_ok,t203548_ok,t203549_ok]
  decide +kernel
def t191045 : CertTree := (.conflictDup 4 6 8 11)
theorem t191045_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,11,13,2,3] [] [] t191045 = true := by
  decide +kernel
def t191044 : CertTree := (.conflictDup 0 3 6 8)
theorem t191044_ok : checkTreeNode 12 85 14 [1,6,13,4,8,10,9,11,0,2,3] [] [] t191044 = true := by
  decide +kernel
def t191043 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t191043_ok : checkTreeNode 12 85 14 [1,6,0,4,8,10,9,11,0,2,3] [13] [] t191043 = true := by
  decide +kernel
def t191042 : CertTree := (.branch false t203544 [(2,t203545),(7,t203546)])
theorem t191042_ok : checkTreeNode 12 85 14 [1,6,0,4,8,9,10,0,11,2,3] [] [] t191042 = true := by
  dsimp only [t191042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203544_ok,t203545_ok,t203546_ok]
  decide +kernel
def t190449 : CertTree := (.conflictDup 4 6 8 11)
theorem t190449_ok : checkTreeNode 12 85 14 [1,3,12,10,11,9,8,6,13,2,5] [] [] t190449 = true := by
  decide +kernel
def t190448 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t190448_ok : checkTreeNode 12 85 14 [1,3,12,10,11,9,8,6,0,2,5] [13] [] t190448 = true := by
  decide +kernel
def t190447 : CertTree := (.conflictDup 5 7 8 11)
theorem t190447_ok : checkTreeNode 12 85 14 [1,3,11,10,9,8,12,6,13,2,5] [] [] t190447 = true := by
  decide +kernel
def t190446 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t190446_ok : checkTreeNode 12 85 14 [1,3,11,10,9,8,12,6,0,2,5] [13] [] t190446 = true := by
  decide +kernel
def t190445 : CertTree := (.branch false t203219 [(3,t203220),(8,t203221)])
theorem t190445_ok : checkTreeNode 12 85 14 [1,3,9,0,11,8,10,6,0,2,5] [] [] t190445 = true := by
  dsimp only [t190445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203219_ok,t203220_ok,t203221_ok]
  decide +kernel
def t190444 : CertTree := (.branch false t203216 [(3,t203217),(8,t203218)])
theorem t190444_ok : checkTreeNode 12 85 14 [1,3,9,0,10,8,11,6,0,2,5] [] [] t190444 = true := by
  dsimp only [t190444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203216_ok,t203217_ok,t203218_ok]
  decide +kernel
def t190443 : CertTree := (.branch false t203213 [(6,t203214),(8,t203215)])
theorem t190443_ok : checkTreeNode 12 85 14 [1,3,9,11,10,8,0,6,0,2,5] [] [] t190443 = true := by
  dsimp only [t190443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203213_ok,t203214_ok,t203215_ok]
  decide +kernel
def t166144 : CertTree := (.advance 8 10 t191054)
theorem t166144_ok : checkTreeNode 12 85 13 [1,6,0,4,8,0,10,9,11,2,3] [] [] t166144 = true := by
  dsimp only [t166144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191054_ok]
  decide +kernel
def t166143 : CertTree := (.branch false t191051 [(2,t191052),(8,t191053)])
theorem t166143_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,11,9,0,2,3] [] [] t166143 = true := by
  dsimp only [t166143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191051_ok,t191052_ok,t191053_ok]
  decide +kernel
def t166142 : CertTree := (.advance 8 10 t191050)
theorem t166142_ok : checkTreeNode 12 85 13 [1,6,0,4,8,0,9,10,11,2,3] [] [] t166142 = true := by
  dsimp only [t166142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191050_ok]
  decide +kernel
def t166141 : CertTree := (.branch false t191047 [(5,t191048),(8,t191049)])
theorem t166141_ok : checkTreeNode 12 85 13 [1,6,11,4,8,0,9,10,0,2,3] [] [] t166141 = true := by
  dsimp only [t166141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191047_ok,t191048_ok,t191049_ok]
  decide +kernel
def t166140 : CertTree := (.advance 8 10 t191046)
theorem t166140_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,9,0,11,2,3] [] [] t166140 = true := by
  dsimp only [t166140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191046_ok]
  decide +kernel
def t166139 : CertTree := (.branch false t191043 [(2,t191044),(8,t191045)])
theorem t166139_ok : checkTreeNode 12 85 13 [1,6,0,4,8,10,9,11,0,2,3] [] [] t166139 = true := by
  dsimp only [t166139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191043_ok,t191044_ok,t191045_ok]
  decide +kernel
def t166138 : CertTree := (.advance 8 10 t191042)
theorem t166138_ok : checkTreeNode 12 85 13 [1,6,0,4,8,9,10,0,11,2,3] [] [] t166138 = true := by
  dsimp only [t166138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191042_ok]
  decide +kernel
def t165149 : CertTree := (.conflictDup 4 6 8 11)
theorem t165149_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,8,6,12,2,5] [] [] t165149 = true := by
  decide +kernel
def t165148 : CertTree := (.conflictDup 2 4 5 8)
theorem t165148_ok : checkTreeNode 12 85 13 [1,3,12,11,10,9,8,6,0,2,5] [] [] t165148 = true := by
  decide +kernel
def t165147 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165147_ok : checkTreeNode 12 85 13 [1,3,0,11,10,9,8,6,0,2,5] [12] [] t165147 = true := by
  decide +kernel
def t165146 : CertTree := (.conflictDup 6 8 8 10)
theorem t165146_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,8,6,12,2,5] [] [] t165146 = true := by
  decide +kernel
def t165145 : CertTree := (.branch false t190448 [(8,t190449)])
theorem t165145_ok : checkTreeNode 12 85 13 [1,3,12,10,11,9,8,6,0,2,5] [] [] t165145 = true := by
  dsimp only [t165145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190448_ok,t190449_ok]
  decide +kernel
def t165144 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165144_ok : checkTreeNode 12 85 13 [1,3,0,10,11,9,8,6,0,2,5] [12] [] t165144 = true := by
  decide +kernel
def t165143 : CertTree := (.conflictDup 4 6 8 11)
theorem t165143_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,8,6,12,2,5] [] [] t165143 = true := by
  decide +kernel
def t165142 : CertTree := (.conflictDup 0 4 4 7)
theorem t165142_ok : checkTreeNode 12 85 13 [1,3,12,11,9,10,8,6,0,2,5] [] [] t165142 = true := by
  decide +kernel
def t165141 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165141_ok : checkTreeNode 12 85 13 [1,3,0,11,9,10,8,6,0,2,5] [12] [] t165141 = true := by
  decide +kernel
def t165140 : CertTree := (.conflictDup 6 8 8 10)
theorem t165140_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,8,6,12,2,5] [] [] t165140 = true := by
  decide +kernel
def t165139 : CertTree := (.conflictDup 1 4 5 8)
theorem t165139_ok : checkTreeNode 12 85 13 [1,3,12,9,11,10,8,6,0,2,5] [] [] t165139 = true := by
  decide +kernel
def t165138 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165138_ok : checkTreeNode 12 85 13 [1,3,0,9,11,10,8,6,0,2,5] [12] [] t165138 = true := by
  decide +kernel
def t165137 : CertTree := (.conflictDup 4 6 7 9)
theorem t165137_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,9,6,12,2,5] [] [] t165137 = true := by
  decide +kernel
def t165136 : CertTree := (.conflictDup 1 3 6 8)
theorem t165136_ok : checkTreeNode 12 85 13 [1,3,12,11,10,8,9,6,0,2,5] [] [] t165136 = true := by
  decide +kernel
def t165135 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165135_ok : checkTreeNode 12 85 13 [1,3,0,11,10,8,9,6,0,2,5] [12] [] t165135 = true := by
  decide +kernel
def t165134 : CertTree := (.conflictDup 4 6 8 11)
theorem t165134_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,9,6,12,2,5] [] [] t165134 = true := by
  decide +kernel
def t165133 : CertTree := (.conflictDup 1 3 6 8)
theorem t165133_ok : checkTreeNode 12 85 13 [1,3,12,10,11,8,9,6,0,2,5] [] [] t165133 = true := by
  decide +kernel
def t165132 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165132_ok : checkTreeNode 12 85 13 [1,3,0,10,11,8,9,6,0,2,5] [12] [] t165132 = true := by
  decide +kernel
def t165131 : CertTree := (.conflictDup 4 6 8 11)
theorem t165131_ok : checkTreeNode 12 85 13 [1,3,10,0,11,8,9,6,12,2,5] [] [] t165131 = true := by
  decide +kernel
def t165130 : CertTree := (.conflictDup 3 5 5 8)
theorem t165130_ok : checkTreeNode 12 85 13 [1,3,10,12,11,8,9,6,0,2,5] [] [] t165130 = true := by
  decide +kernel
def t165129 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165129_ok : checkTreeNode 12 85 13 [1,3,10,0,11,8,9,6,0,2,5] [12] [] t165129 = true := by
  decide +kernel
def t165128 : CertTree := (.conflictDup 0 3 8 10)
theorem t165128_ok : checkTreeNode 12 85 13 [1,3,10,11,0,8,9,6,12,2,5] [] [] t165128 = true := by
  decide +kernel
def t165127 : CertTree := (.conflictDup 3 5 5 8)
theorem t165127_ok : checkTreeNode 12 85 13 [1,3,10,11,12,8,9,6,0,2,5] [] [] t165127 = true := by
  decide +kernel
def t165126 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t165126_ok : checkTreeNode 12 85 13 [1,3,10,11,0,8,9,6,0,2,5] [12] [] t165126 = true := by
  decide +kernel
def t165125 : CertTree := (.conflictDup 3 5 7 10)
theorem t165125_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,10,6,12,2,5] [] [] t165125 = true := by
  decide +kernel
def t165124 : CertTree := (.conflictDup 0 3 6 8)
theorem t165124_ok : checkTreeNode 12 85 13 [1,3,12,11,9,8,10,6,0,2,5] [] [] t165124 = true := by
  decide +kernel
def t165123 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165123_ok : checkTreeNode 12 85 13 [1,3,0,11,9,8,10,6,0,2,5] [12] [] t165123 = true := by
  decide +kernel
def t165122 : CertTree := (.conflictDup 1 3 8 10)
theorem t165122_ok : checkTreeNode 12 85 13 [1,3,11,0,9,8,10,6,12,2,5] [] [] t165122 = true := by
  decide +kernel
def t165121 : CertTree := (.conflictDup 0 4 4 7)
theorem t165121_ok : checkTreeNode 12 85 13 [1,3,11,12,9,8,10,6,0,2,5] [] [] t165121 = true := by
  decide +kernel
def t165120 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t165120_ok : checkTreeNode 12 85 13 [1,3,11,0,9,8,10,6,0,2,5] [12] [] t165120 = true := by
  decide +kernel
def t165119 : CertTree := (.conflictDup 3 5 8 11)
theorem t165119_ok : checkTreeNode 12 85 13 [1,3,11,10,9,8,0,6,12,2,5] [] [] t165119 = true := by
  decide +kernel
def t165118 : CertTree := (.branch false t190446 [(8,t190447)])
theorem t165118_ok : checkTreeNode 12 85 13 [1,3,11,10,9,8,12,6,0,2,5] [] [] t165118 = true := by
  dsimp only [t165118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190446_ok,t190447_ok]
  decide +kernel
def t165117 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165117_ok : checkTreeNode 12 85 13 [1,3,11,10,9,8,0,6,0,2,5] [12] [] t165117 = true := by
  decide +kernel
def t165116 : CertTree := (.conflictDup 0 3 8 10)
theorem t165116_ok : checkTreeNode 12 85 13 [1,3,10,11,9,8,0,6,12,2,5] [] [] t165116 = true := by
  decide +kernel
def t165115 : CertTree := (.conflictDup 3 5 5 7)
theorem t165115_ok : checkTreeNode 12 85 13 [1,3,10,11,9,8,12,6,0,2,5] [] [] t165115 = true := by
  decide +kernel
def t165114 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165114_ok : checkTreeNode 12 85 13 [1,3,10,11,9,8,0,6,0,2,5] [12] [] t165114 = true := by
  decide +kernel
def t165113 : CertTree := (.conflictDup 4 6 8 11)
theorem t165113_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,10,6,12,2,5] [] [] t165113 = true := by
  decide +kernel
def t165112 : CertTree := (.conflictDup 0 3 6 8)
theorem t165112_ok : checkTreeNode 12 85 13 [1,3,12,9,11,8,10,6,0,2,5] [] [] t165112 = true := by
  decide +kernel
def t165111 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165111_ok : checkTreeNode 12 85 13 [1,3,0,9,11,8,10,6,0,2,5] [12] [] t165111 = true := by
  decide +kernel
def t165110 : CertTree := (.conflictDup 3 5 8 11)
theorem t165110_ok : checkTreeNode 12 85 13 [1,3,11,9,10,8,0,6,12,2,5] [] [] t165110 = true := by
  decide +kernel
def t165109 : CertTree := (.conflictDup 4 6 6 8)
theorem t165109_ok : checkTreeNode 12 85 13 [1,3,11,9,10,8,12,6,0,2,5] [] [] t165109 = true := by
  decide +kernel
def t165108 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t165108_ok : checkTreeNode 12 85 13 [1,3,11,9,10,8,0,6,0,2,5] [12] [] t165108 = true := by
  decide +kernel
def t165107 : CertTree := (.advance 0 3 t190445)
theorem t165107_ok : checkTreeNode 12 85 13 [1,3,9,0,11,8,10,6,0,2,5] [] [] t165107 = true := by
  dsimp only [t165107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190445_ok]
  decide +kernel
def t165106 : CertTree := (.advance 0 3 t190444)
theorem t165106_ok : checkTreeNode 12 85 13 [1,3,9,0,10,8,11,6,0,2,5] [] [] t165106 = true := by
  dsimp only [t165106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190444_ok]
  decide +kernel
def t165105 : CertTree := (.advance 0 3 t190443)
theorem t165105_ok : checkTreeNode 12 85 13 [1,3,9,11,10,8,0,6,0,2,5] [] [] t165105 = true := by
  dsimp only [t165105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190443_ok]
  decide +kernel
def t130082 : CertTree := (.advance 3 5 t166144)
theorem t130082_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,10,9,11,2,3] [] [] t130082 = true := by
  dsimp only [t130082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166144_ok]
  decide +kernel
def t130081 : CertTree := (.conflictDup 4 6 6 8)
theorem t130081_ok : checkTreeNode 12 85 12 [1,6,0,4,8,11,10,9,0,2,3] [] [] t130081 = true := by
  decide +kernel
def t130080 : CertTree := (.dual 6 [(1,p 0x2e5a504473143188)] [])
theorem t130080_ok : checkTreeNode 12 85 12 [1,6,11,4,8,0,10,9,0,2,3] [] [] t130080 = true := by
  decide +kernel
def t130079 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130079_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,10,9,0,2,3] [11] [] t130079 = true := by
  decide +kernel
def t130078 : CertTree := (.conflictDup 3 6 7 10)
theorem t130078_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,0,9,11,2,3] [] [] t130078 = true := by
  decide +kernel
def t130077 : CertTree := (.advance 3 5 t166143)
theorem t130077_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,11,9,0,2,3] [] [] t130077 = true := by
  dsimp only [t130077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166143_ok]
  decide +kernel
def t130076 : CertTree := (.conflictDup 0 3 4 6)
theorem t130076_ok : checkTreeNode 12 85 12 [1,6,11,4,8,10,0,9,0,2,3] [] [] t130076 = true := by
  decide +kernel
def t130075 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130075_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,0,9,0,2,3] [11] [] t130075 = true := by
  decide +kernel
def t130074 : CertTree := (.advance 3 5 t166142)
theorem t130074_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,9,10,11,2,3] [] [] t130074 = true := by
  dsimp only [t130074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166142_ok]
  decide +kernel
def t130073 : CertTree := (.conflictDup 4 6 6 8)
theorem t130073_ok : checkTreeNode 12 85 12 [1,6,0,4,8,11,9,10,0,2,3] [] [] t130073 = true := by
  decide +kernel
def t130072 : CertTree := (.advance 3 5 t166141)
theorem t130072_ok : checkTreeNode 12 85 12 [1,6,11,4,8,0,9,10,0,2,3] [] [] t130072 = true := by
  dsimp only [t130072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166141_ok]
  decide +kernel
def t130071 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t130071_ok : checkTreeNode 12 85 12 [1,6,0,4,8,0,9,10,0,2,3] [11] [] t130071 = true := by
  decide +kernel
def t130070 : CertTree := (.advance 3 5 t166140)
theorem t130070_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,9,0,11,2,3] [] [] t130070 = true := by
  dsimp only [t130070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166140_ok]
  decide +kernel
def t130069 : CertTree := (.advance 3 5 t166139)
theorem t130069_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,9,11,0,2,3] [] [] t130069 = true := by
  dsimp only [t130069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166139_ok]
  decide +kernel
def t130068 : CertTree := (.conflictDup 0 3 4 6)
theorem t130068_ok : checkTreeNode 12 85 12 [1,6,11,4,8,10,9,0,0,2,3] [] [] t130068 = true := by
  decide +kernel
def t130067 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130067_ok : checkTreeNode 12 85 12 [1,6,0,4,8,10,9,0,0,2,3] [11] [] t130067 = true := by
  decide +kernel
def t130066 : CertTree := (.conflictDup 3 6 7 9)
theorem t130066_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,0,10,11,2,3] [] [] t130066 = true := by
  decide +kernel
def t130065 : CertTree := (.conflictDup 3 6 6 8)
theorem t130065_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,11,10,0,2,3] [] [] t130065 = true := by
  decide +kernel
def t130064 : CertTree := (.conflictDup 1 3 4 6)
theorem t130064_ok : checkTreeNode 12 85 12 [1,6,11,4,8,9,0,10,0,2,3] [] [] t130064 = true := by
  decide +kernel
def t130063 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t130063_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,0,10,0,2,3] [11] [] t130063 = true := by
  decide +kernel
def t130062 : CertTree := (.advance 3 5 t166138)
theorem t130062_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,10,0,11,2,3] [] [] t130062 = true := by
  dsimp only [t130062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166138_ok]
  decide +kernel
def t130061 : CertTree := (.conflictDup 3 6 6 8)
theorem t130061_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,10,11,0,2,3] [] [] t130061 = true := by
  decide +kernel
def t130060 : CertTree := (.conflictDup 1 3 4 6)
theorem t130060_ok : checkTreeNode 12 85 12 [1,6,11,4,8,9,10,0,0,2,3] [] [] t130060 = true := by
  decide +kernel
def t130059 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t130059_ok : checkTreeNode 12 85 12 [1,6,0,4,8,9,10,0,0,2,3] [11] [] t130059 = true := by
  decide +kernel
def t128328 : CertTree := (.conflictDup 4 6 7 10)
theorem t128328_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,8,6,11,2,5] [] [] t128328 = true := by
  decide +kernel
def t128327 : CertTree := (.branch false t165147 [(2,t165148),(8,t165149)])
theorem t128327_ok : checkTreeNode 12 85 12 [1,3,0,11,10,9,8,6,0,2,5] [] [] t128327 = true := by
  dsimp only [t128327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165147_ok,t165148_ok,t165149_ok]
  decide +kernel
def t128326 : CertTree := (.conflictDup 1 3 6 8)
theorem t128326_ok : checkTreeNode 12 85 12 [1,3,11,0,10,9,8,6,0,2,5] [] [] t128326 = true := by
  decide +kernel
def t128325 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128325_ok : checkTreeNode 12 85 12 [1,3,0,0,10,9,8,6,0,2,5] [11] [] t128325 = true := by
  decide +kernel
def t128324 : CertTree := (.conflictDup 5 7 7 9)
theorem t128324_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,8,6,11,2,5] [] [] t128324 = true := by
  decide +kernel
def t128323 : CertTree := (.branch false t165144 [(2,t165145),(8,t165146)])
theorem t128323_ok : checkTreeNode 12 85 12 [1,3,0,10,11,9,8,6,0,2,5] [] [] t128323 = true := by
  dsimp only [t128323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165144_ok,t165145_ok,t165146_ok]
  decide +kernel
def t128322 : CertTree := (.conflictDup 1 3 6 8)
theorem t128322_ok : checkTreeNode 12 85 12 [1,3,11,10,0,9,8,6,0,2,5] [] [] t128322 = true := by
  decide +kernel
def t128321 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128321_ok : checkTreeNode 12 85 12 [1,3,0,10,0,9,8,6,0,2,5] [11] [] t128321 = true := by
  decide +kernel
def t128320 : CertTree := (.conflictDup 5 7 8 11)
theorem t128320_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,8,6,11,2,5] [] [] t128320 = true := by
  decide +kernel
def t128319 : CertTree := (.branch false t165141 [(2,t165142),(8,t165143)])
theorem t128319_ok : checkTreeNode 12 85 12 [1,3,0,11,9,10,8,6,0,2,5] [] [] t128319 = true := by
  dsimp only [t128319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165141_ok,t165142_ok,t165143_ok]
  decide +kernel
def t128318 : CertTree := (.conflictDup 1 3 6 8)
theorem t128318_ok : checkTreeNode 12 85 12 [1,3,11,0,9,10,8,6,0,2,5] [] [] t128318 = true := by
  decide +kernel
def t128317 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128317_ok : checkTreeNode 12 85 12 [1,3,0,0,9,10,8,6,0,2,5] [11] [] t128317 = true := by
  decide +kernel
def t128316 : CertTree := (.conflictDup 3 5 7 10)
theorem t128316_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,8,6,11,2,5] [] [] t128316 = true := by
  decide +kernel
def t128315 : CertTree := (.conflictDup 3 5 5 7)
theorem t128315_ok : checkTreeNode 12 85 12 [1,3,0,10,9,11,8,6,0,2,5] [] [] t128315 = true := by
  decide +kernel
def t128314 : CertTree := (.conflictDup 1 3 6 8)
theorem t128314_ok : checkTreeNode 12 85 12 [1,3,11,10,9,0,8,6,0,2,5] [] [] t128314 = true := by
  decide +kernel
def t128313 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128313_ok : checkTreeNode 12 85 12 [1,3,0,10,9,0,8,6,0,2,5] [11] [] t128313 = true := by
  decide +kernel
def t128312 : CertTree := (.conflictDup 5 7 8 11)
theorem t128312_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,8,6,11,2,5] [] [] t128312 = true := by
  decide +kernel
def t128311 : CertTree := (.branch false t165138 [(2,t165139),(8,t165140)])
theorem t128311_ok : checkTreeNode 12 85 12 [1,3,0,9,11,10,8,6,0,2,5] [] [] t128311 = true := by
  dsimp only [t128311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165138_ok,t165139_ok,t165140_ok]
  decide +kernel
def t128310 : CertTree := (.conflictDup 1 3 6 8)
theorem t128310_ok : checkTreeNode 12 85 12 [1,3,11,9,0,10,8,6,0,2,5] [] [] t128310 = true := by
  decide +kernel
def t128309 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128309_ok : checkTreeNode 12 85 12 [1,3,0,9,0,10,8,6,0,2,5] [11] [] t128309 = true := by
  decide +kernel
def t128308 : CertTree := (.conflictDup 3 5 7 10)
theorem t128308_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,8,6,11,2,5] [] [] t128308 = true := by
  decide +kernel
def t128307 : CertTree := (.conflictDup 3 5 5 7)
theorem t128307_ok : checkTreeNode 12 85 12 [1,3,0,9,10,11,8,6,0,2,5] [] [] t128307 = true := by
  decide +kernel
def t128306 : CertTree := (.conflictDup 1 3 6 8)
theorem t128306_ok : checkTreeNode 12 85 12 [1,3,11,9,10,0,8,6,0,2,5] [] [] t128306 = true := by
  decide +kernel
def t128305 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128305_ok : checkTreeNode 12 85 12 [1,3,0,9,10,0,8,6,0,2,5] [11] [] t128305 = true := by
  decide +kernel
def t128304 : CertTree := (.conflictDup 4 6 8 11)
theorem t128304_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,9,6,11,2,5] [] [] t128304 = true := by
  decide +kernel
def t128303 : CertTree := (.branch false t165135 [(2,t165136),(8,t165137)])
theorem t128303_ok : checkTreeNode 12 85 12 [1,3,0,11,10,8,9,6,0,2,5] [] [] t128303 = true := by
  dsimp only [t128303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165135_ok,t165136_ok,t165137_ok]
  decide +kernel
def t128302 : CertTree := (.conflictDup 0 3 6 8)
theorem t128302_ok : checkTreeNode 12 85 12 [1,3,11,0,10,8,9,6,0,2,5] [] [] t128302 = true := by
  decide +kernel
def t128301 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128301_ok : checkTreeNode 12 85 12 [1,3,0,0,10,8,9,6,0,2,5] [11] [] t128301 = true := by
  decide +kernel
def t128300 : CertTree := (.conflictDup 5 7 7 9)
theorem t128300_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,9,6,11,2,5] [] [] t128300 = true := by
  decide +kernel
def t128299 : CertTree := (.branch false t165132 [(2,t165133),(8,t165134)])
theorem t128299_ok : checkTreeNode 12 85 12 [1,3,0,10,11,8,9,6,0,2,5] [] [] t128299 = true := by
  dsimp only [t128299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165132_ok,t165133_ok,t165134_ok]
  decide +kernel
def t128298 : CertTree := (.conflictDup 0 3 6 8)
theorem t128298_ok : checkTreeNode 12 85 12 [1,3,11,10,0,8,9,6,0,2,5] [] [] t128298 = true := by
  decide +kernel
def t128297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128297_ok : checkTreeNode 12 85 12 [1,3,0,10,0,8,9,6,0,2,5] [11] [] t128297 = true := by
  decide +kernel
def t128296 : CertTree := (.conflictDup 1 3 8 10)
theorem t128296_ok : checkTreeNode 12 85 12 [1,3,10,0,0,8,9,6,11,2,5] [] [] t128296 = true := by
  decide +kernel
def t128295 : CertTree := (.branch false t165129 [(3,t165130),(8,t165131)])
theorem t128295_ok : checkTreeNode 12 85 12 [1,3,10,0,11,8,9,6,0,2,5] [] [] t128295 = true := by
  dsimp only [t128295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165129_ok,t165130_ok,t165131_ok]
  decide +kernel
def t128294 : CertTree := (.branch false t165126 [(4,t165127),(8,t165128)])
theorem t128294_ok : checkTreeNode 12 85 12 [1,3,10,11,0,8,9,6,0,2,5] [] [] t128294 = true := by
  dsimp only [t128294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165126_ok,t165127_ok,t165128_ok]
  decide +kernel
def t128293 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t128293_ok : checkTreeNode 12 85 12 [1,3,10,0,0,8,9,6,0,2,5] [11] [] t128293 = true := by
  decide +kernel
def t128292 : CertTree := (.conflictDup 5 7 8 11)
theorem t128292_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,10,6,11,2,5] [] [] t128292 = true := by
  decide +kernel
def t128291 : CertTree := (.branch false t165123 [(2,t165124),(8,t165125)])
theorem t128291_ok : checkTreeNode 12 85 12 [1,3,0,11,9,8,10,6,0,2,5] [] [] t128291 = true := by
  dsimp only [t128291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165123_ok,t165124_ok,t165125_ok]
  decide +kernel
def t128290 : CertTree := (.branch false t165120 [(3,t165121),(8,t165122)])
theorem t128290_ok : checkTreeNode 12 85 12 [1,3,11,0,9,8,10,6,0,2,5] [] [] t128290 = true := by
  dsimp only [t128290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165120_ok,t165121_ok,t165122_ok]
  decide +kernel
def t128289 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128289_ok : checkTreeNode 12 85 12 [1,3,0,0,9,8,10,6,0,2,5] [11] [] t128289 = true := by
  decide +kernel
def t128288 : CertTree := (.conflictDup 3 5 7 10)
theorem t128288_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,0,6,11,2,5] [] [] t128288 = true := by
  decide +kernel
def t128287 : CertTree := (.conflictDup 4 6 6 8)
theorem t128287_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,11,6,0,2,5] [] [] t128287 = true := by
  decide +kernel
def t128286 : CertTree := (.branch false t165117 [(6,t165118),(8,t165119)])
theorem t128286_ok : checkTreeNode 12 85 12 [1,3,11,10,9,8,0,6,0,2,5] [] [] t128286 = true := by
  dsimp only [t128286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165117_ok,t165118_ok,t165119_ok]
  decide +kernel
def t128285 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128285_ok : checkTreeNode 12 85 12 [1,3,0,10,9,8,0,6,0,2,5] [11] [] t128285 = true := by
  decide +kernel
def t128284 : CertTree := (.conflictDup 1 3 8 10)
theorem t128284_ok : checkTreeNode 12 85 12 [1,3,10,0,9,8,0,6,11,2,5] [] [] t128284 = true := by
  decide +kernel
def t128283 : CertTree := (.conflictDup 4 6 6 8)
theorem t128283_ok : checkTreeNode 12 85 12 [1,3,10,0,9,8,11,6,0,2,5] [] [] t128283 = true := by
  decide +kernel
def t128282 : CertTree := (.branch false t165114 [(6,t165115),(8,t165116)])
theorem t128282_ok : checkTreeNode 12 85 12 [1,3,10,11,9,8,0,6,0,2,5] [] [] t128282 = true := by
  dsimp only [t128282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165114_ok,t165115_ok,t165116_ok]
  decide +kernel
def t128281 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128281_ok : checkTreeNode 12 85 12 [1,3,10,0,9,8,0,6,0,2,5] [11] [] t128281 = true := by
  decide +kernel
def t128280 : CertTree := (.conflictDup 5 7 8 11)
theorem t128280_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,10,6,11,2,5] [] [] t128280 = true := by
  decide +kernel
def t128279 : CertTree := (.branch false t165111 [(2,t165112),(8,t165113)])
theorem t128279_ok : checkTreeNode 12 85 12 [1,3,0,9,11,8,10,6,0,2,5] [] [] t128279 = true := by
  dsimp only [t128279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165111_ok,t165112_ok,t165113_ok]
  decide +kernel
def t128278 : CertTree := (.conflictDup 0 4 5 8)
theorem t128278_ok : checkTreeNode 12 85 12 [1,3,11,9,0,8,10,6,0,2,5] [] [] t128278 = true := by
  decide +kernel
def t128277 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t128277_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,10,6,0,2,5] [11] [] t128277 = true := by
  decide +kernel
def t128276 : CertTree := (.conflictDup 4 6 8 11)
theorem t128276_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,0,6,11,2,5] [] [] t128276 = true := by
  decide +kernel
def t128275 : CertTree := (.conflictDup 3 5 5 7)
theorem t128275_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,11,6,0,2,5] [] [] t128275 = true := by
  decide +kernel
def t128274 : CertTree := (.branch false t165108 [(6,t165109),(8,t165110)])
theorem t128274_ok : checkTreeNode 12 85 12 [1,3,11,9,10,8,0,6,0,2,5] [] [] t128274 = true := by
  dsimp only [t128274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165108_ok,t165109_ok,t165110_ok]
  decide +kernel
def t128273 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t128273_ok : checkTreeNode 12 85 12 [1,3,0,9,10,8,0,6,0,2,5] [11] [] t128273 = true := by
  decide +kernel
def t128272 : CertTree := (.conflictDup 1 3 8 10)
theorem t128272_ok : checkTreeNode 12 85 12 [1,3,10,9,0,8,0,6,11,2,5] [] [] t128272 = true := by
  decide +kernel
def t128271 : CertTree := (.conflictDup 2 4 5 7)
theorem t128271_ok : checkTreeNode 12 85 12 [1,3,10,9,0,8,11,6,0,2,5] [] [] t128271 = true := by
  decide +kernel
def t128270 : CertTree := (.conflictDup 2 4 4 6)
theorem t128270_ok : checkTreeNode 12 85 12 [1,3,10,9,11,8,0,6,0,2,5] [] [] t128270 = true := by
  decide +kernel
def t128269 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t128269_ok : checkTreeNode 12 85 12 [1,3,10,9,0,8,0,6,0,2,5] [11] [] t128269 = true := by
  decide +kernel
def t128268 : CertTree := (.conflictDup 5 7 8 11)
theorem t128268_ok : checkTreeNode 12 85 12 [1,3,9,0,0,8,10,6,11,2,5] [] [] t128268 = true := by
  decide +kernel
def t128267 : CertTree := (.advance 1 3 t165107)
theorem t128267_ok : checkTreeNode 12 85 12 [1,3,9,0,11,8,10,6,0,2,5] [] [] t128267 = true := by
  dsimp only [t128267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165107_ok]
  decide +kernel
def t128266 : CertTree := (.conflictDup 0 4 5 8)
theorem t128266_ok : checkTreeNode 12 85 12 [1,3,9,11,0,8,10,6,0,2,5] [] [] t128266 = true := by
  decide +kernel
def t128265 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t128265_ok : checkTreeNode 12 85 12 [1,3,9,0,0,8,10,6,0,2,5] [11] [] t128265 = true := by
  decide +kernel
def t128264 : CertTree := (.conflictDup 4 6 8 11)
theorem t128264_ok : checkTreeNode 12 85 12 [1,3,9,0,10,8,0,6,11,2,5] [] [] t128264 = true := by
  decide +kernel
def t128263 : CertTree := (.advance 1 3 t165106)
theorem t128263_ok : checkTreeNode 12 85 12 [1,3,9,0,10,8,11,6,0,2,5] [] [] t128263 = true := by
  dsimp only [t128263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165106_ok]
  decide +kernel
def t128262 : CertTree := (.advance 1 3 t165105)
theorem t128262_ok : checkTreeNode 12 85 12 [1,3,9,11,10,8,0,6,0,2,5] [] [] t128262 = true := by
  dsimp only [t128262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165105_ok]
  decide +kernel
def t128261 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t128261_ok : checkTreeNode 12 85 12 [1,3,9,0,10,8,0,6,0,2,5] [11] [] t128261 = true := by
  decide +kernel
def t92483 : CertTree := (.conflictDup 3 5 8 10)
theorem t92483_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,0,9,10,2,3] [] [] t92483 = true := by
  decide +kernel
def t92482 : CertTree := (.branch false t130079 [(2,t130080),(5,t130081),(8,t130082)])
theorem t92482_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,10,9,0,2,3] [] [] t92482 = true := by
  dsimp only [t92482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130079_ok,t130080_ok,t130081_ok,t130082_ok]
  decide +kernel
def t92481 : CertTree := (.branch false t130075 [(2,t130076),(6,t130077),(8,t130078)])
theorem t92481_ok : checkTreeNode 12 85 11 [1,6,0,4,8,10,0,9,0,2,3] [] [] t92481 = true := by
  dsimp only [t92481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130075_ok,t130076_ok,t130077_ok,t130078_ok]
  decide +kernel
def t92480 : CertTree := (.dual 10003 [(1429,p 0xb9694134473143188),(1428,p 0x1e318c)] [])
theorem t92480_ok : checkTreeNode 12 85 11 [1,6,10,4,8,0,0,9,0,2,3] [] [] t92480 = true := by
  decide +kernel
def t92479 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t92479_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,0,9,0,2,3] [10] [] t92479 = true := by
  decide +kernel
def t92478 : CertTree := (.conflictDup 3 5 8 10)
theorem t92478_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,9,0,10,2,3] [] [] t92478 = true := by
  decide +kernel
def t92477 : CertTree := (.branch false t130071 [(2,t130072),(5,t130073),(8,t130074)])
theorem t92477_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,9,10,0,2,3] [] [] t92477 = true := by
  dsimp only [t92477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130071_ok,t130072_ok,t130073_ok,t130074_ok]
  decide +kernel
def t92476 : CertTree := (.branch false t130067 [(2,t130068),(7,t130069),(8,t130070)])
theorem t92476_ok : checkTreeNode 12 85 11 [1,6,0,4,8,10,9,0,0,2,3] [] [] t92476 = true := by
  dsimp only [t92476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130067_ok,t130068_ok,t130069_ok,t130070_ok]
  decide +kernel
def t92475 : CertTree := (.dual 6 [(1,p 0xbae420e4473143188)] [])
theorem t92475_ok : checkTreeNode 12 85 11 [1,6,10,4,8,0,9,0,0,2,3] [] [] t92475 = true := by
  decide +kernel
def t92474 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t92474_ok : checkTreeNode 12 85 11 [1,6,0,4,8,0,9,0,0,2,3] [10] [] t92474 = true := by
  decide +kernel
def t92473 : CertTree := (.conflictDup 3 5 8 10)
theorem t92473_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,0,0,10,2,3] [] [] t92473 = true := by
  decide +kernel
def t92472 : CertTree := (.branch false t130063 [(2,t130064),(6,t130065),(8,t130066)])
theorem t92472_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,0,10,0,2,3] [] [] t92472 = true := by
  dsimp only [t92472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130063_ok,t130064_ok,t130065_ok,t130066_ok]
  decide +kernel
def t92471 : CertTree := (.branch false t130059 [(2,t130060),(7,t130061),(8,t130062)])
theorem t92471_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,10,0,0,2,3] [] [] t92471 = true := by
  dsimp only [t92471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130059_ok,t130060_ok,t130061_ok,t130062_ok]
  decide +kernel
def t92470 : CertTree := (.conflictDup 0 3 4 6)
theorem t92470_ok : checkTreeNode 12 85 11 [1,6,10,4,8,9,0,0,0,2,3] [] [] t92470 = true := by
  decide +kernel
def t92469 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t92469_ok : checkTreeNode 12 85 11 [1,6,0,4,8,9,0,0,0,2,3] [10] [] t92469 = true := by
  decide +kernel
def t90879 : CertTree := (.conflictDup 5 7 8 11)
theorem t90879_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,8,6,10,2,5] [] [] t90879 = true := by
  decide +kernel
def t90878 : CertTree := (.branch false t128325 [(2,t128326),(3,t128327),(8,t128328)])
theorem t90878_ok : checkTreeNode 12 85 11 [1,3,0,0,10,9,8,6,0,2,5] [] [] t90878 = true := by
  dsimp only [t90878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128325_ok,t128326_ok,t128327_ok,t128328_ok]
  decide +kernel
def t90877 : CertTree := (.branch false t128321 [(2,t128322),(4,t128323),(8,t128324)])
theorem t90877_ok : checkTreeNode 12 85 11 [1,3,0,10,0,9,8,6,0,2,5] [] [] t90877 = true := by
  dsimp only [t90877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128321_ok,t128322_ok,t128323_ok,t128324_ok]
  decide +kernel
def t90876 : CertTree := (.conflictDup 0 3 6 8)
theorem t90876_ok : checkTreeNode 12 85 11 [1,3,10,0,0,9,8,6,0,2,5] [] [] t90876 = true := by
  decide +kernel
def t90875 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90875_ok : checkTreeNode 12 85 11 [1,3,0,0,0,9,8,6,0,2,5] [10] [] t90875 = true := by
  decide +kernel
def t90874 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t90874_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,8,6,10,2,5] [] [] t90874 = true := by
  decide +kernel
def t90873 : CertTree := (.branch false t128317 [(2,t128318),(3,t128319),(8,t128320)])
theorem t90873_ok : checkTreeNode 12 85 11 [1,3,0,0,9,10,8,6,0,2,5] [] [] t90873 = true := by
  dsimp only [t90873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128317_ok,t128318_ok,t128319_ok,t128320_ok]
  decide +kernel
def t90872 : CertTree := (.branch false t128313 [(2,t128314),(5,t128315),(8,t128316)])
theorem t90872_ok : checkTreeNode 12 85 11 [1,3,0,10,9,0,8,6,0,2,5] [] [] t90872 = true := by
  dsimp only [t90872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128313_ok,t128314_ok,t128315_ok,t128316_ok]
  decide +kernel
def t90871 : CertTree := (.conflictDup 0 3 6 8)
theorem t90871_ok : checkTreeNode 12 85 11 [1,3,10,0,9,0,8,6,0,2,5] [] [] t90871 = true := by
  decide +kernel
def t90870 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t90870_ok : checkTreeNode 12 85 11 [1,3,0,0,9,0,8,6,0,2,5] [10] [] t90870 = true := by
  decide +kernel
def t90869 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t90869_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,8,6,10,2,5] [] [] t90869 = true := by
  decide +kernel
def t90868 : CertTree := (.branch false t128309 [(2,t128310),(4,t128311),(8,t128312)])
theorem t90868_ok : checkTreeNode 12 85 11 [1,3,0,9,0,10,8,6,0,2,5] [] [] t90868 = true := by
  dsimp only [t90868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128309_ok,t128310_ok,t128311_ok,t128312_ok]
  decide +kernel
def t90867 : CertTree := (.branch false t128305 [(2,t128306),(5,t128307),(8,t128308)])
theorem t90867_ok : checkTreeNode 12 85 11 [1,3,0,9,10,0,8,6,0,2,5] [] [] t90867 = true := by
  dsimp only [t90867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128305_ok,t128306_ok,t128307_ok,t128308_ok]
  decide +kernel
def t90866 : CertTree := (.conflictDup 0 3 6 8)
theorem t90866_ok : checkTreeNode 12 85 11 [1,3,10,9,0,0,8,6,0,2,5] [] [] t90866 = true := by
  decide +kernel
def t90865 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90865_ok : checkTreeNode 12 85 11 [1,3,0,9,0,0,8,6,0,2,5] [10] [] t90865 = true := by
  decide +kernel
def t90864 : CertTree := (.conflictDup 5 7 8 11)
theorem t90864_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,9,6,10,2,5] [] [] t90864 = true := by
  decide +kernel
def t90863 : CertTree := (.branch false t128301 [(2,t128302),(3,t128303),(8,t128304)])
theorem t90863_ok : checkTreeNode 12 85 11 [1,3,0,0,10,8,9,6,0,2,5] [] [] t90863 = true := by
  dsimp only [t90863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128301_ok,t128302_ok,t128303_ok,t128304_ok]
  decide +kernel
def t90862 : CertTree := (.branch false t128297 [(2,t128298),(4,t128299),(8,t128300)])
theorem t90862_ok : checkTreeNode 12 85 11 [1,3,0,10,0,8,9,6,0,2,5] [] [] t90862 = true := by
  dsimp only [t90862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128297_ok,t128298_ok,t128299_ok,t128300_ok]
  decide +kernel
def t90861 : CertTree := (.branch false t128293 [(3,t128294),(4,t128295),(8,t128296)])
theorem t90861_ok : checkTreeNode 12 85 11 [1,3,10,0,0,8,9,6,0,2,5] [] [] t90861 = true := by
  dsimp only [t90861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128293_ok,t128294_ok,t128295_ok,t128296_ok]
  decide +kernel
def t90860 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t90860_ok : checkTreeNode 12 85 11 [1,3,0,0,0,8,9,6,0,2,5] [10] [] t90860 = true := by
  decide +kernel
def t90859 : CertTree := (.conflictDup 4 6 8 11)
theorem t90859_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,0,6,10,2,5] [] [] t90859 = true := by
  decide +kernel
def t90858 : CertTree := (.branch false t128289 [(2,t128290),(3,t128291),(8,t128292)])
theorem t90858_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,10,6,0,2,5] [] [] t90858 = true := by
  dsimp only [t90858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128289_ok,t128290_ok,t128291_ok,t128292_ok]
  decide +kernel
def t90857 : CertTree := (.branch false t128285 [(2,t128286),(6,t128287),(8,t128288)])
theorem t90857_ok : checkTreeNode 12 85 11 [1,3,0,10,9,8,0,6,0,2,5] [] [] t90857 = true := by
  dsimp only [t90857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128285_ok,t128286_ok,t128287_ok,t128288_ok]
  decide +kernel
def t90856 : CertTree := (.branch false t128281 [(3,t128282),(6,t128283),(8,t128284)])
theorem t90856_ok : checkTreeNode 12 85 11 [1,3,10,0,9,8,0,6,0,2,5] [] [] t90856 = true := by
  dsimp only [t90856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128281_ok,t128282_ok,t128283_ok,t128284_ok]
  decide +kernel
def t90855 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90855_ok : checkTreeNode 12 85 11 [1,3,0,0,9,8,0,6,0,2,5] [10] [] t90855 = true := by
  decide +kernel
def t90854 : CertTree := (.dual 4 [(1,p 0x111ce61a294824318818c2),(1,p 0x739c294a)] [])
theorem t90854_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,0,6,10,2,5] [] [] t90854 = true := by
  decide +kernel
def t90853 : CertTree := (.branch false t128277 [(2,t128278),(4,t128279),(8,t128280)])
theorem t90853_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,10,6,0,2,5] [] [] t90853 = true := by
  dsimp only [t90853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128277_ok,t128278_ok,t128279_ok,t128280_ok]
  decide +kernel
def t90852 : CertTree := (.branch false t128273 [(2,t128274),(6,t128275),(8,t128276)])
theorem t90852_ok : checkTreeNode 12 85 11 [1,3,0,9,10,8,0,6,0,2,5] [] [] t90852 = true := by
  dsimp only [t90852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128273_ok,t128274_ok,t128275_ok,t128276_ok]
  decide +kernel
def t90851 : CertTree := (.branch false t128269 [(4,t128270),(6,t128271),(8,t128272)])
theorem t90851_ok : checkTreeNode 12 85 11 [1,3,10,9,0,8,0,6,0,2,5] [] [] t90851 = true := by
  dsimp only [t90851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128269_ok,t128270_ok,t128271_ok,t128272_ok]
  decide +kernel
def t90850 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90850_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,0,6,0,2,5] [10] [] t90850 = true := by
  decide +kernel
def t90849 : CertTree := (.conflictDup 1 3 8 10)
theorem t90849_ok : checkTreeNode 12 85 11 [1,3,9,0,0,8,0,6,10,2,5] [] [] t90849 = true := by
  decide +kernel
def t90848 : CertTree := (.branch false t128265 [(3,t128266),(4,t128267),(8,t128268)])
theorem t90848_ok : checkTreeNode 12 85 11 [1,3,9,0,0,8,10,6,0,2,5] [] [] t90848 = true := by
  dsimp only [t90848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128265_ok,t128266_ok,t128267_ok,t128268_ok]
  decide +kernel
def t90847 : CertTree := (.branch false t128261 [(3,t128262),(6,t128263),(8,t128264)])
theorem t90847_ok : checkTreeNode 12 85 11 [1,3,9,0,10,8,0,6,0,2,5] [] [] t90847 = true := by
  dsimp only [t90847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128261_ok,t128262_ok,t128263_ok,t128264_ok]
  decide +kernel
def t90846 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a2948),(2,p 0x739c294a)] [])
theorem t90846_ok : checkTreeNode 12 85 11 [1,3,9,10,0,8,0,6,0,2,5] [] [] t90846 = true := by
  decide +kernel
def t90845 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t90845_ok : checkTreeNode 12 85 11 [1,3,9,0,0,8,0,6,0,2,5] [10] [] t90845 = true := by
  decide +kernel
def t55988 : CertTree := (.dual 2 [(1,p 0x113c631820c6),(1,p 0x89e318c)] [])
theorem t55988_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,0,0,9,2,3] [] [] t55988 = true := by
  decide +kernel
def t55987 : CertTree := (.branch false t92479 [(2,t92480),(5,t92481),(6,t92482),(8,t92483)])
theorem t55987_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,0,9,0,2,3] [] [] t55987 = true := by
  dsimp only [t55987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92479_ok,t92480_ok,t92481_ok,t92482_ok,t92483_ok]
  decide +kernel
def t55986 : CertTree := (.branch false t92474 [(2,t92475),(5,t92476),(7,t92477),(8,t92478)])
theorem t55986_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,9,0,0,2,3] [] [] t55986 = true := by
  dsimp only [t55986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92474_ok,t92475_ok,t92476_ok,t92477_ok,t92478_ok]
  decide +kernel
def t55985 : CertTree := (.branch false t92469 [(2,t92470),(6,t92471),(7,t92472),(8,t92473)])
theorem t55985_ok : checkTreeNode 12 85 10 [1,6,0,4,8,9,0,0,0,2,3] [] [] t55985 = true := by
  dsimp only [t55985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t92469_ok,t92470_ok,t92471_ok,t92472_ok,t92473_ok]
  decide +kernel
def t55984 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t55984_ok : checkTreeNode 12 85 10 [1,6,9,4,8,0,0,0,0,2,3] [] [] t55984 = true := by
  decide +kernel
def t55983 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t55983_ok : checkTreeNode 12 85 10 [1,6,0,4,8,0,0,0,0,2,3] [9] [] t55983 = true := by
  decide +kernel
def t54569 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t54569_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,8,6,9,2,5] [] [] t54569 = true := by
  decide +kernel
def t54568 : CertTree := (.branch false t90875 [(2,t90876),(3,t90877),(4,t90878),(8,t90879)])
theorem t54568_ok : checkTreeNode 12 85 10 [1,3,0,0,0,9,8,6,0,2,5] [] [] t54568 = true := by
  dsimp only [t54568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90875_ok,t90876_ok,t90877_ok,t90878_ok,t90879_ok]
  decide +kernel
def t54567 : CertTree := (.branch false t90870 [(2,t90871),(3,t90872),(5,t90873),(8,t90874)])
theorem t54567_ok : checkTreeNode 12 85 10 [1,3,0,0,9,0,8,6,0,2,5] [] [] t54567 = true := by
  dsimp only [t54567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90870_ok,t90871_ok,t90872_ok,t90873_ok,t90874_ok]
  decide +kernel
def t54566 : CertTree := (.branch false t90865 [(2,t90866),(4,t90867),(5,t90868),(8,t90869)])
theorem t54566_ok : checkTreeNode 12 85 10 [1,3,0,9,0,0,8,6,0,2,5] [] [] t54566 = true := by
  dsimp only [t54566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90865_ok,t90866_ok,t90867_ok,t90868_ok,t90869_ok]
  decide +kernel
def t54565 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t54565_ok : checkTreeNode 12 85 10 [1,3,9,0,0,0,8,6,0,2,5] [] [] t54565 = true := by
  decide +kernel
def t54564 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t54564_ok : checkTreeNode 12 85 10 [1,3,0,0,0,0,8,6,0,2,5] [9] [] t54564 = true := by
  decide +kernel
def t54563 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t54563_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,0,6,9,2,5] [] [] t54563 = true := by
  decide +kernel
def t54562 : CertTree := (.branch false t90860 [(2,t90861),(3,t90862),(4,t90863),(8,t90864)])
theorem t54562_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,9,6,0,2,5] [] [] t54562 = true := by
  dsimp only [t54562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90860_ok,t90861_ok,t90862_ok,t90863_ok,t90864_ok]
  decide +kernel
def t54561 : CertTree := (.branch false t90855 [(2,t90856),(3,t90857),(6,t90858),(8,t90859)])
theorem t54561_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,0,6,0,2,5] [] [] t54561 = true := by
  dsimp only [t54561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90855_ok,t90856_ok,t90857_ok,t90858_ok,t90859_ok]
  decide +kernel
def t54560 : CertTree := (.branch false t90850 [(2,t90851),(4,t90852),(6,t90853),(8,t90854)])
theorem t54560_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,0,6,0,2,5] [] [] t54560 = true := by
  dsimp only [t54560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90850_ok,t90851_ok,t90852_ok,t90853_ok,t90854_ok]
  decide +kernel
def t54559 : CertTree := (.branch false t90845 [(3,t90846),(4,t90847),(6,t90848),(8,t90849)])
theorem t54559_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,0,6,0,2,5] [] [] t54559 = true := by
  dsimp only [t54559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90845_ok,t90846_ok,t90847_ok,t90848_ok,t90849_ok]
  decide +kernel
def t54558 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t54558_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,0,6,0,2,5] [9] [] t54558 = true := by
  decide +kernel
def t29962 : CertTree := (.branch false t55983 [(2,t55984),(5,t55985),(6,t55986),(7,t55987),(8,t55988)])
theorem t29962_ok : checkTreeNode 12 85 9 [1,6,0,4,8,0,0,0,0,2,3] [] [] t29962 = true := by
  dsimp only [t29962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55983_ok,t55984_ok,t55985_ok,t55986_ok,t55987_ok,t55988_ok]
  decide +kernel
def t29961 : CertTree := (.dual 3 [(1,p 0x2e8a279a2948)] [])
theorem t29961_ok : checkTreeNode 12 85 9 [1,6,8,4,0,0,0,0,0,2,3] [] [] t29961 = true := by
  decide +kernel
def t29960 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t29960_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,0,0,2,3] [8] [] t29960 = true := by
  decide +kernel
def t29081 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t29081_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,0,6,8,2,5] [] [] t29081 = true := by
  decide +kernel
def t29080 : CertTree := (.branch false t54564 [(2,t54565),(3,t54566),(4,t54567),(5,t54568),(8,t54569)])
theorem t29080_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,8,6,0,2,5] [] [] t29080 = true := by
  dsimp only [t29080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54564_ok,t54565_ok,t54566_ok,t54567_ok,t54568_ok,t54569_ok]
  decide +kernel
def t29079 : CertTree := (.branch false t54558 [(2,t54559),(3,t54560),(4,t54561),(6,t54562),(8,t54563)])
theorem t29079_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,0,6,0,2,5] [] [] t29079 = true := by
  dsimp only [t29079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54558_ok,t54559_ok,t54560_ok,t54561_ok,t54562_ok,t54563_ok]
  decide +kernel
end Pure12L85
