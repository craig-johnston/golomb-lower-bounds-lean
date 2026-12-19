import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210760 : CertTree := (.conflictDup 1 3 7 11)
theorem t210760_ok : checkTreeNode 12 85 17 [1,6,16,4,11,13,10,8,9,3,2] [] [] t210760 = true := by
  decide +kernel
def t210759 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210759_ok : checkTreeNode 12 85 17 [1,6,0,4,11,13,10,8,9,3,2] [16] [] t210759 = true := by
  decide +kernel
def t209828 : CertTree := (.conflictDup 1 4 7 11)
theorem t209828_ok : checkTreeNode 12 85 16 [1,6,15,4,14,10,9,12,8,3,2] [] [] t209828 = true := by
  decide +kernel
def t209827 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209827_ok : checkTreeNode 12 85 16 [1,6,0,4,14,10,9,12,8,3,2] [15] [] t209827 = true := by
  decide +kernel
def t209826 : CertTree := (.conflictDup 3 6 7 10)
theorem t209826_ok : checkTreeNode 12 85 16 [1,6,14,4,12,10,9,15,8,3,2] [] [] t209826 = true := by
  decide +kernel
def t209825 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t209825_ok : checkTreeNode 12 85 16 [1,6,14,4,12,10,9,0,8,3,2] [15] [] t209825 = true := by
  decide +kernel
def t209824 : CertTree := (.branch false t210759 [(2,t210760)])
theorem t209824_ok : checkTreeNode 12 85 16 [1,6,0,4,11,13,10,8,9,3,2] [] [] t209824 = true := by
  dsimp only [t209824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210759_ok,t210760_ok]
  decide +kernel
def t206525 : CertTree := (.conflictDup 5 7 7 11)
theorem t206525_ok : checkTreeNode 12 85 15 [1,6,0,4,12,14,9,10,8,3,2] [] [] t206525 = true := by
  decide +kernel
def t206524 : CertTree := (.conflictDup 0 3 7 10)
theorem t206524_ok : checkTreeNode 12 85 15 [1,6,14,4,12,0,9,10,8,3,2] [] [] t206524 = true := by
  decide +kernel
def t206523 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206523_ok : checkTreeNode 12 85 15 [1,6,0,4,12,0,9,10,8,3,2] [14] [] t206523 = true := by
  decide +kernel
def t206522 : CertTree := (.branch false t209827 [(2,t209828)])
theorem t206522_ok : checkTreeNode 12 85 15 [1,6,0,4,14,10,9,12,8,3,2] [] [] t206522 = true := by
  dsimp only [t206522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209827_ok,t209828_ok]
  decide +kernel
def t206521 : CertTree := (.conflictDup 0 4 7 11)
theorem t206521_ok : checkTreeNode 12 85 15 [1,6,14,4,0,10,9,12,8,3,2] [] [] t206521 = true := by
  decide +kernel
def t206520 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206520_ok : checkTreeNode 12 85 15 [1,6,0,4,0,10,9,12,8,3,2] [14] [] t206520 = true := by
  decide +kernel
def t206519 : CertTree := (.conflictDup 4 6 7 9)
theorem t206519_ok : checkTreeNode 12 85 15 [1,6,0,4,12,10,9,14,8,3,2] [] [] t206519 = true := by
  decide +kernel
def t206518 : CertTree := (.branch false t209825 [(7,t209826)])
theorem t206518_ok : checkTreeNode 12 85 15 [1,6,14,4,12,10,9,0,8,3,2] [] [] t206518 = true := by
  dsimp only [t206518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209825_ok,t209826_ok]
  decide +kernel
def t206517 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206517_ok : checkTreeNode 12 85 15 [1,6,0,4,12,10,9,0,8,3,2] [14] [] t206517 = true := by
  decide +kernel
def t206516 : CertTree := (.conflictDup 4 6 7 10)
theorem t206516_ok : checkTreeNode 12 85 15 [1,6,0,4,14,9,10,12,8,3,2] [] [] t206516 = true := by
  decide +kernel
def t206515 : CertTree := (.conflictDup 0 4 7 11)
theorem t206515_ok : checkTreeNode 12 85 15 [1,6,14,4,0,9,10,12,8,3,2] [] [] t206515 = true := by
  decide +kernel
def t206514 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t206514_ok : checkTreeNode 12 85 15 [1,6,0,4,0,9,10,12,8,3,2] [14] [] t206514 = true := by
  decide +kernel
def t206513 : CertTree := (.conflictDup 3 6 7 10)
theorem t206513_ok : checkTreeNode 12 85 15 [1,6,0,4,12,9,10,14,8,3,2] [] [] t206513 = true := by
  decide +kernel
def t206512 : CertTree := (.conflictDup 0 3 4 6)
theorem t206512_ok : checkTreeNode 12 85 15 [1,6,14,4,12,9,10,0,8,3,2] [] [] t206512 = true := by
  decide +kernel
def t206511 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206511_ok : checkTreeNode 12 85 15 [1,6,0,4,12,9,10,0,8,3,2] [14] [] t206511 = true := by
  decide +kernel
def t206510 : CertTree := (.advance 3 5 t209824)
theorem t206510_ok : checkTreeNode 12 85 15 [1,6,0,4,11,13,10,8,9,3,2] [] [] t206510 = true := by
  dsimp only [t206510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209824_ok]
  decide +kernel
def t197142 : CertTree := (.branch false t206523 [(2,t206524),(5,t206525)])
theorem t197142_ok : checkTreeNode 12 85 14 [1,6,0,4,12,0,9,10,8,3,2] [] [] t197142 = true := by
  dsimp only [t197142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206523_ok,t206524_ok,t206525_ok]
  decide +kernel
def t197141 : CertTree := (.branch false t206520 [(2,t206521),(4,t206522)])
theorem t197141_ok : checkTreeNode 12 85 14 [1,6,0,4,0,10,9,12,8,3,2] [] [] t197141 = true := by
  dsimp only [t197141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206520_ok,t206521_ok,t206522_ok]
  decide +kernel
def t197140 : CertTree := (.branch false t206517 [(2,t206518),(7,t206519)])
theorem t197140_ok : checkTreeNode 12 85 14 [1,6,0,4,12,10,9,0,8,3,2] [] [] t197140 = true := by
  dsimp only [t197140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206517_ok,t206518_ok,t206519_ok]
  decide +kernel
def t197139 : CertTree := (.branch false t206514 [(2,t206515),(4,t206516)])
theorem t197139_ok : checkTreeNode 12 85 14 [1,6,0,4,0,9,10,12,8,3,2] [] [] t197139 = true := by
  dsimp only [t197139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206514_ok,t206515_ok,t206516_ok]
  decide +kernel
def t197138 : CertTree := (.branch false t206511 [(2,t206512),(7,t206513)])
theorem t197138_ok : checkTreeNode 12 85 14 [1,6,0,4,12,9,10,0,8,3,2] [] [] t197138 = true := by
  dsimp only [t197138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206511_ok,t206512_ok,t206513_ok]
  decide +kernel
def t197137 : CertTree := (.conflictDup 3 5 7 9)
theorem t197137_ok : checkTreeNode 12 85 14 [1,6,0,4,13,11,10,8,9,3,2] [] [] t197137 = true := by
  decide +kernel
def t197136 : CertTree := (.conflictDup 0 3 7 10)
theorem t197136_ok : checkTreeNode 12 85 14 [1,6,13,4,0,11,10,8,9,3,2] [] [] t197136 = true := by
  decide +kernel
def t197135 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197135_ok : checkTreeNode 12 85 14 [1,6,0,4,0,11,10,8,9,3,2] [13] [] t197135 = true := by
  decide +kernel
def t197134 : CertTree := (.advance 8 11 t206510)
theorem t197134_ok : checkTreeNode 12 85 14 [1,6,0,4,11,13,10,8,9,3,2] [] [] t197134 = true := by
  dsimp only [t197134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206510_ok]
  decide +kernel
def t197133 : CertTree := (.conflictDup 0 3 7 10)
theorem t197133_ok : checkTreeNode 12 85 14 [1,6,13,4,11,0,10,8,9,3,2] [] [] t197133 = true := by
  decide +kernel
def t197132 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t197132_ok : checkTreeNode 12 85 14 [1,6,0,4,11,0,10,8,9,3,2] [13] [] t197132 = true := by
  decide +kernel
def t197131 : CertTree := (.conflictDup 3 5 7 9)
theorem t197131_ok : checkTreeNode 12 85 14 [1,6,0,4,13,10,11,8,9,3,2] [] [] t197131 = true := by
  decide +kernel
def t197130 : CertTree := (.conflictDup 0 3 7 10)
theorem t197130_ok : checkTreeNode 12 85 14 [1,6,13,4,0,10,11,8,9,3,2] [] [] t197130 = true := by
  decide +kernel
def t197129 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t197129_ok : checkTreeNode 12 85 14 [1,6,0,4,0,10,11,8,9,3,2] [13] [] t197129 = true := by
  decide +kernel
def t197128 : CertTree := (.conflictDup 4 6 6 8)
theorem t197128_ok : checkTreeNode 12 85 14 [1,6,0,4,11,10,13,8,9,3,2] [] [] t197128 = true := by
  decide +kernel
def t197127 : CertTree := (.conflictDup 0 3 7 10)
theorem t197127_ok : checkTreeNode 12 85 14 [1,6,13,4,11,10,0,8,9,3,2] [] [] t197127 = true := by
  decide +kernel
def t197126 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t197126_ok : checkTreeNode 12 85 14 [1,6,0,4,11,10,0,8,9,3,2] [13] [] t197126 = true := by
  decide +kernel
def t197125 : CertTree := (.conflictDup 1 3 8 11)
theorem t197125_ok : checkTreeNode 12 85 14 [1,6,12,4,10,11,9,8,13,3,2] [] [] t197125 = true := by
  decide +kernel
def t197124 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t197124_ok : checkTreeNode 12 85 14 [1,6,12,4,10,11,9,8,0,3,2] [13] [] t197124 = true := by
  decide +kernel
def t177553 : CertTree := (.conflictDup 0 3 8 10)
theorem t177553_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,11,10,12,3,2] [] [] t177553 = true := by
  decide +kernel
def t177552 : CertTree := (.conflictDup 1 5 5 8)
theorem t177552_ok : checkTreeNode 12 85 13 [1,6,8,12,4,9,11,10,0,3,2] [] [] t177552 = true := by
  decide +kernel
def t177551 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177551_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,11,10,0,3,2] [12] [] t177551 = true := by
  decide +kernel
def t177550 : CertTree := (.conflictDup 0 3 8 10)
theorem t177550_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,10,11,12,3,2] [] [] t177550 = true := by
  decide +kernel
def t177549 : CertTree := (.conflictDup 1 5 5 8)
theorem t177549_ok : checkTreeNode 12 85 13 [1,6,8,12,4,9,10,11,0,3,2] [] [] t177549 = true := by
  decide +kernel
def t177548 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177548_ok : checkTreeNode 12 85 13 [1,6,8,0,4,9,10,11,0,3,2] [12] [] t177548 = true := by
  decide +kernel
def t177226 : CertTree := (.conflictDup 5 7 7 10)
theorem t177226_ok : checkTreeNode 12 85 13 [1,6,0,4,0,12,9,10,8,3,2] [] [] t177226 = true := by
  decide +kernel
def t177225 : CertTree := (.advance 8 11 t197142)
theorem t177225_ok : checkTreeNode 12 85 13 [1,6,0,4,12,0,9,10,8,3,2] [] [] t177225 = true := by
  dsimp only [t177225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197142_ok]
  decide +kernel
def t177224 : CertTree := (.conflictDup 0 4 7 11)
theorem t177224_ok : checkTreeNode 12 85 13 [1,6,12,4,0,0,9,10,8,3,2] [] [] t177224 = true := by
  decide +kernel
def t177223 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t177223_ok : checkTreeNode 12 85 13 [1,6,0,4,0,0,9,10,8,3,2] [12] [] t177223 = true := by
  decide +kernel
def t177222 : CertTree := (.advance 8 11 t197141)
theorem t177222_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,9,12,8,3,2] [] [] t177222 = true := by
  dsimp only [t177222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197141_ok]
  decide +kernel
def t177221 : CertTree := (.advance 8 11 t197140)
theorem t177221_ok : checkTreeNode 12 85 13 [1,6,0,4,12,10,9,0,8,3,2] [] [] t177221 = true := by
  dsimp only [t177221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197140_ok]
  decide +kernel
def t177220 : CertTree := (.conflictDup 0 3 5 7)
theorem t177220_ok : checkTreeNode 12 85 13 [1,6,12,4,0,10,9,0,8,3,2] [] [] t177220 = true := by
  decide +kernel
def t177219 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t177219_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,9,0,8,3,2] [12] [] t177219 = true := by
  decide +kernel
def t177218 : CertTree := (.conflictDup 5 7 7 10)
theorem t177218_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,12,10,8,3,2] [] [] t177218 = true := by
  decide +kernel
def t177217 : CertTree := (.conflictDup 4 6 7 10)
theorem t177217_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,0,10,8,3,2] [] [] t177217 = true := by
  decide +kernel
def t177216 : CertTree := (.conflictDup 0 4 7 11)
theorem t177216_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,0,10,8,3,2] [] [] t177216 = true := by
  decide +kernel
def t177215 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t177215_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,0,10,8,3,2] [12] [] t177215 = true := by
  decide +kernel
def t177214 : CertTree := (.advance 8 11 t197139)
theorem t177214_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,10,12,8,3,2] [] [] t177214 = true := by
  dsimp only [t177214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197139_ok]
  decide +kernel
def t177213 : CertTree := (.advance 8 11 t197138)
theorem t177213_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,10,0,8,3,2] [] [] t177213 = true := by
  dsimp only [t177213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197138_ok]
  decide +kernel
def t177212 : CertTree := (.conflictDup 0 3 5 7)
theorem t177212_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,10,0,8,3,2] [] [] t177212 = true := by
  decide +kernel
def t177211 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t177211_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,10,0,8,3,2] [12] [] t177211 = true := by
  decide +kernel
def t177210 : CertTree := (.branch false t197135 [(2,t197136),(4,t197137)])
theorem t177210_ok : checkTreeNode 12 85 13 [1,6,0,4,0,11,10,8,9,3,2] [] [] t177210 = true := by
  dsimp only [t177210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197135_ok,t197136_ok,t197137_ok]
  decide +kernel
def t177209 : CertTree := (.branch false t197132 [(2,t197133),(5,t197134)])
theorem t177209_ok : checkTreeNode 12 85 13 [1,6,0,4,11,0,10,8,9,3,2] [] [] t177209 = true := by
  dsimp only [t177209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197132_ok,t197133_ok,t197134_ok]
  decide +kernel
def t177208 : CertTree := (.branch false t197129 [(2,t197130),(4,t197131)])
theorem t177208_ok : checkTreeNode 12 85 13 [1,6,0,4,0,10,11,8,9,3,2] [] [] t177208 = true := by
  dsimp only [t177208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197129_ok,t197130_ok,t197131_ok]
  decide +kernel
def t177207 : CertTree := (.branch false t197126 [(2,t197127),(6,t197128)])
theorem t177207_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,0,8,9,3,2] [] [] t177207 = true := by
  dsimp only [t177207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197126_ok,t197127_ok,t197128_ok]
  decide +kernel
def t177206 : CertTree := (.conflictDup 4 6 7 11)
theorem t177206_ok : checkTreeNode 12 85 13 [1,6,0,4,12,11,9,8,10,3,2] [] [] t177206 = true := by
  decide +kernel
def t177205 : CertTree := (.conflictDup 0 4 7 11)
theorem t177205_ok : checkTreeNode 12 85 13 [1,6,12,4,0,11,9,8,10,3,2] [] [] t177205 = true := by
  decide +kernel
def t177204 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177204_ok : checkTreeNode 12 85 13 [1,6,0,4,0,11,9,8,10,3,2] [12] [] t177204 = true := by
  decide +kernel
def t177203 : CertTree := (.conflictDup 6 8 8 11)
theorem t177203_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,9,8,12,3,2] [] [] t177203 = true := by
  decide +kernel
def t177202 : CertTree := (.conflictDup 2 5 5 8)
theorem t177202_ok : checkTreeNode 12 85 13 [1,6,12,4,11,10,9,8,0,3,2] [] [] t177202 = true := by
  decide +kernel
def t177201 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177201_ok : checkTreeNode 12 85 13 [1,6,0,4,11,10,9,8,0,3,2] [12] [] t177201 = true := by
  decide +kernel
def t177200 : CertTree := (.conflictDup 6 8 8 11)
theorem t177200_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,9,8,12,3,2] [] [] t177200 = true := by
  decide +kernel
def t177199 : CertTree := (.branch false t197124 [(8,t197125)])
theorem t177199_ok : checkTreeNode 12 85 13 [1,6,12,4,10,11,9,8,0,3,2] [] [] t177199 = true := by
  dsimp only [t177199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197124_ok,t197125_ok]
  decide +kernel
def t177198 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177198_ok : checkTreeNode 12 85 13 [1,6,0,4,10,11,9,8,0,3,2] [12] [] t177198 = true := by
  decide +kernel
def t177197 : CertTree := (.conflictDup 4 6 7 10)
theorem t177197_ok : checkTreeNode 12 85 13 [1,6,0,4,12,9,11,8,10,3,2] [] [] t177197 = true := by
  decide +kernel
def t177196 : CertTree := (.conflictDup 0 4 7 11)
theorem t177196_ok : checkTreeNode 12 85 13 [1,6,12,4,0,9,11,8,10,3,2] [] [] t177196 = true := by
  decide +kernel
def t177195 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t177195_ok : checkTreeNode 12 85 13 [1,6,0,4,0,9,11,8,10,3,2] [12] [] t177195 = true := by
  decide +kernel
def t177194 : CertTree := (.conflictDup 3 5 8 10)
theorem t177194_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,10,8,12,3,2] [] [] t177194 = true := by
  decide +kernel
def t177193 : CertTree := (.conflictDup 1 3 6 8)
theorem t177193_ok : checkTreeNode 12 85 13 [1,6,12,4,11,9,10,8,0,3,2] [] [] t177193 = true := by
  decide +kernel
def t177192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177192_ok : checkTreeNode 12 85 13 [1,6,0,4,11,9,10,8,0,3,2] [12] [] t177192 = true := by
  decide +kernel
def t177191 : CertTree := (.conflictDup 1 3 8 11)
theorem t177191_ok : checkTreeNode 12 85 13 [1,6,11,4,10,9,0,8,12,3,2] [] [] t177191 = true := by
  decide +kernel
def t177190 : CertTree := (.conflictDup 1 4 5 7)
theorem t177190_ok : checkTreeNode 12 85 13 [1,6,11,4,10,9,12,8,0,3,2] [] [] t177190 = true := by
  decide +kernel
def t177189 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177189_ok : checkTreeNode 12 85 13 [1,6,11,4,10,9,0,8,0,3,2] [12] [] t177189 = true := by
  decide +kernel
def t177188 : CertTree := (.conflictDup 5 7 7 10)
theorem t177188_ok : checkTreeNode 12 85 13 [1,6,0,4,9,12,10,8,11,3,2] [] [] t177188 = true := by
  decide +kernel
def t177187 : CertTree := (.conflictDup 2 4 8 11)
theorem t177187_ok : checkTreeNode 12 85 13 [1,6,12,4,9,0,10,8,11,3,2] [] [] t177187 = true := by
  decide +kernel
def t177186 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t177186_ok : checkTreeNode 12 85 13 [1,6,0,4,9,0,10,8,11,3,2] [12] [] t177186 = true := by
  decide +kernel
def t177185 : CertTree := (.conflictDup 4 6 7 9)
theorem t177185_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,10,8,12,3,2] [] [] t177185 = true := by
  decide +kernel
def t177184 : CertTree := (.conflictDup 1 3 6 8)
theorem t177184_ok : checkTreeNode 12 85 13 [1,6,12,4,9,11,10,8,0,3,2] [] [] t177184 = true := by
  decide +kernel
def t177183 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t177183_ok : checkTreeNode 12 85 13 [1,6,0,4,9,11,10,8,0,3,2] [12] [] t177183 = true := by
  decide +kernel
def t177182 : CertTree := (.conflictDup 1 3 8 11)
theorem t177182_ok : checkTreeNode 12 85 13 [1,6,11,4,9,10,0,8,12,3,2] [] [] t177182 = true := by
  decide +kernel
def t177181 : CertTree := (.conflictDup 1 5 5 8)
theorem t177181_ok : checkTreeNode 12 85 13 [1,6,11,4,9,10,12,8,0,3,2] [] [] t177181 = true := by
  decide +kernel
def t177180 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t177180_ok : checkTreeNode 12 85 13 [1,6,11,4,9,10,0,8,0,3,2] [12] [] t177180 = true := by
  decide +kernel
def t177179 : CertTree := (.conflictDup 1 3 8 10)
theorem t177179_ok : checkTreeNode 12 85 13 [1,6,9,4,0,11,10,8,12,3,2] [] [] t177179 = true := by
  decide +kernel
def t177178 : CertTree := (.conflictDup 0 3 3 5)
theorem t177178_ok : checkTreeNode 12 85 13 [1,6,9,4,12,11,10,8,0,3,2] [] [] t177178 = true := by
  decide +kernel
def t177177 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t177177_ok : checkTreeNode 12 85 13 [1,6,9,4,0,11,10,8,0,3,2] [12] [] t177177 = true := by
  decide +kernel
def t144636 : CertTree := (.conflictDup 1 3 8 10)
theorem t144636_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,10,9,11,3,2] [] [] t144636 = true := by
  decide +kernel
def t144635 : CertTree := (.conflictDup 0 3 4 6)
theorem t144635_ok : checkTreeNode 12 85 12 [1,6,8,0,4,11,10,9,0,3,2] [] [] t144635 = true := by
  decide +kernel
def t144634 : CertTree := (.conflictDup 2 4 6 8)
theorem t144634_ok : checkTreeNode 12 85 12 [1,6,8,11,4,0,10,9,0,3,2] [] [] t144634 = true := by
  decide +kernel
def t144633 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144633_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,10,9,0,3,2] [11] [] t144633 = true := by
  decide +kernel
def t144632 : CertTree := (.conflictDup 1 3 8 10)
theorem t144632_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,9,10,11,3,2] [] [] t144632 = true := by
  decide +kernel
def t144631 : CertTree := (.conflictDup 0 3 4 6)
theorem t144631_ok : checkTreeNode 12 85 12 [1,6,8,0,4,11,9,10,0,3,2] [] [] t144631 = true := by
  decide +kernel
def t144630 : CertTree := (.conflictDup 2 4 6 8)
theorem t144630_ok : checkTreeNode 12 85 12 [1,6,8,11,4,0,9,10,0,3,2] [] [] t144630 = true := by
  decide +kernel
def t144629 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t144629_ok : checkTreeNode 12 85 12 [1,6,8,0,4,0,9,10,0,3,2] [11] [] t144629 = true := by
  decide +kernel
def t144628 : CertTree := (.conflictDup 1 3 8 10)
theorem t144628_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,0,10,11,3,2] [] [] t144628 = true := by
  decide +kernel
def t144627 : CertTree := (.branch false t177551 [(3,t177552),(8,t177553)])
theorem t144627_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,11,10,0,3,2] [] [] t144627 = true := by
  dsimp only [t144627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177551_ok,t177552_ok,t177553_ok]
  decide +kernel
def t144626 : CertTree := (.conflictDup 0 3 3 5)
theorem t144626_ok : checkTreeNode 12 85 12 [1,6,8,11,4,9,0,10,0,3,2] [] [] t144626 = true := by
  decide +kernel
def t144625 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t144625_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,0,10,0,3,2] [11] [] t144625 = true := by
  decide +kernel
def t144624 : CertTree := (.conflictDup 1 3 8 10)
theorem t144624_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,10,0,11,3,2] [] [] t144624 = true := by
  decide +kernel
def t144623 : CertTree := (.branch false t177548 [(3,t177549),(8,t177550)])
theorem t144623_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,10,11,0,3,2] [] [] t144623 = true := by
  dsimp only [t144623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177548_ok,t177549_ok,t177550_ok]
  decide +kernel
def t144622 : CertTree := (.conflictDup 2 4 5 7)
theorem t144622_ok : checkTreeNode 12 85 12 [1,6,8,11,4,9,10,0,0,3,2] [] [] t144622 = true := by
  decide +kernel
def t144621 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t144621_ok : checkTreeNode 12 85 12 [1,6,8,0,4,9,10,0,0,3,2] [11] [] t144621 = true := by
  decide +kernel
def t144217 : CertTree := (.branch false t177223 [(2,t177224),(4,t177225),(5,t177226)])
theorem t144217_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,9,10,8,3,2] [] [] t144217 = true := by
  dsimp only [t144217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177223_ok,t177224_ok,t177225_ok,t177226_ok]
  decide +kernel
def t144216 : CertTree := (.branch false t177219 [(2,t177220),(4,t177221),(7,t177222)])
theorem t144216_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,9,0,8,3,2] [] [] t144216 = true := by
  dsimp only [t144216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177219_ok,t177220_ok,t177221_ok,t177222_ok]
  decide +kernel
def t144215 : CertTree := (.branch false t177215 [(2,t177216),(4,t177217),(6,t177218)])
theorem t144215_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,0,10,8,3,2] [] [] t144215 = true := by
  dsimp only [t144215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177215_ok,t177216_ok,t177217_ok,t177218_ok]
  decide +kernel
def t144214 : CertTree := (.branch false t177211 [(2,t177212),(4,t177213),(7,t177214)])
theorem t144214_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,0,8,3,2] [] [] t144214 = true := by
  dsimp only [t144214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177211_ok,t177212_ok,t177213_ok,t177214_ok]
  decide +kernel
def t144213 : CertTree := (.advance 8 10 t177210)
theorem t144213_ok : checkTreeNode 12 85 12 [1,6,0,4,0,11,10,8,9,3,2] [] [] t144213 = true := by
  dsimp only [t144213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177210_ok]
  decide +kernel
def t144212 : CertTree := (.advance 8 10 t177209)
theorem t144212_ok : checkTreeNode 12 85 12 [1,6,0,4,11,0,10,8,9,3,2] [] [] t144212 = true := by
  dsimp only [t144212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177209_ok]
  decide +kernel
def t144211 : CertTree := (.conflictDup 0 4 7 11)
theorem t144211_ok : checkTreeNode 12 85 12 [1,6,11,4,0,0,10,8,9,3,2] [] [] t144211 = true := by
  decide +kernel
def t144210 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144210_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,10,8,9,3,2] [11] [] t144210 = true := by
  decide +kernel
def t144209 : CertTree := (.advance 8 10 t177208)
theorem t144209_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,11,8,9,3,2] [] [] t144209 = true := by
  dsimp only [t144209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177208_ok]
  decide +kernel
def t144208 : CertTree := (.advance 8 10 t177207)
theorem t144208_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,0,8,9,3,2] [] [] t144208 = true := by
  dsimp only [t144208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177207_ok]
  decide +kernel
def t144207 : CertTree := (.conflictDup 0 4 7 11)
theorem t144207_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,0,8,9,3,2] [] [] t144207 = true := by
  decide +kernel
def t144206 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144206_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,0,8,9,3,2] [11] [] t144206 = true := by
  decide +kernel
def t144205 : CertTree := (.branch false t177204 [(2,t177205),(4,t177206)])
theorem t144205_ok : checkTreeNode 12 85 12 [1,6,0,4,0,11,9,8,10,3,2] [] [] t144205 = true := by
  dsimp only [t144205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177204_ok,t177205_ok,t177206_ok]
  decide +kernel
def t144204 : CertTree := (.conflictDup 3 5 8 11)
theorem t144204_ok : checkTreeNode 12 85 12 [1,6,0,4,11,0,9,8,10,3,2] [] [] t144204 = true := by
  decide +kernel
def t144203 : CertTree := (.conflictDup 2 4 8 11)
theorem t144203_ok : checkTreeNode 12 85 12 [1,6,11,4,0,0,9,8,10,3,2] [] [] t144203 = true := by
  decide +kernel
def t144202 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t144202_ok : checkTreeNode 12 85 12 [1,6,0,4,0,0,9,8,10,3,2] [11] [] t144202 = true := by
  decide +kernel
def t144201 : CertTree := (.conflictDup 5 7 7 9)
theorem t144201_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,9,8,11,3,2] [] [] t144201 = true := by
  decide +kernel
def t144200 : CertTree := (.branch false t177201 [(2,t177202),(8,t177203)])
theorem t144200_ok : checkTreeNode 12 85 12 [1,6,0,4,11,10,9,8,0,3,2] [] [] t144200 = true := by
  dsimp only [t144200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177201_ok,t177202_ok,t177203_ok]
  decide +kernel
def t144199 : CertTree := (.conflictDup 1 3 6 8)
theorem t144199_ok : checkTreeNode 12 85 12 [1,6,11,4,0,10,9,8,0,3,2] [] [] t144199 = true := by
  decide +kernel
def t144198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144198_ok : checkTreeNode 12 85 12 [1,6,0,4,0,10,9,8,0,3,2] [11] [] t144198 = true := by
  decide +kernel
def t144197 : CertTree := (.conflictDup 3 5 8 10)
theorem t144197_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,9,8,11,3,2] [] [] t144197 = true := by
  decide +kernel
def t144196 : CertTree := (.branch false t177198 [(2,t177199),(8,t177200)])
theorem t144196_ok : checkTreeNode 12 85 12 [1,6,0,4,10,11,9,8,0,3,2] [] [] t144196 = true := by
  dsimp only [t144196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177198_ok,t177199_ok,t177200_ok]
  decide +kernel
def t144195 : CertTree := (.conflictDup 1 3 6 8)
theorem t144195_ok : checkTreeNode 12 85 12 [1,6,11,4,10,0,9,8,0,3,2] [] [] t144195 = true := by
  decide +kernel
def t144194 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144194_ok : checkTreeNode 12 85 12 [1,6,0,4,10,0,9,8,0,3,2] [11] [] t144194 = true := by
  decide +kernel
def t144193 : CertTree := (.branch false t177195 [(2,t177196),(4,t177197)])
theorem t144193_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,11,8,10,3,2] [] [] t144193 = true := by
  dsimp only [t144193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177195_ok,t177196_ok,t177197_ok]
  decide +kernel
def t144192 : CertTree := (.conflictDup 3 5 8 11)
theorem t144192_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,0,8,10,3,2] [] [] t144192 = true := by
  decide +kernel
def t144191 : CertTree := (.conflictDup 2 4 8 11)
theorem t144191_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,0,8,10,3,2] [] [] t144191 = true := by
  decide +kernel
def t144190 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t144190_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,0,8,10,3,2] [11] [] t144190 = true := by
  decide +kernel
def t144189 : CertTree := (.conflictDup 5 7 7 9)
theorem t144189_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,8,11,3,2] [] [] t144189 = true := by
  decide +kernel
def t144188 : CertTree := (.branch false t177192 [(2,t177193),(8,t177194)])
theorem t144188_ok : checkTreeNode 12 85 12 [1,6,0,4,11,9,10,8,0,3,2] [] [] t144188 = true := by
  dsimp only [t144188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177192_ok,t177193_ok,t177194_ok]
  decide +kernel
def t144187 : CertTree := (.conflictDup 0 3 6 8)
theorem t144187_ok : checkTreeNode 12 85 12 [1,6,11,4,0,9,10,8,0,3,2] [] [] t144187 = true := by
  decide +kernel
def t144186 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t144186_ok : checkTreeNode 12 85 12 [1,6,0,4,0,9,10,8,0,3,2] [11] [] t144186 = true := by
  decide +kernel
def t144185 : CertTree := (.conflictDup 3 5 8 10)
theorem t144185_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,0,8,11,3,2] [] [] t144185 = true := by
  decide +kernel
def t144184 : CertTree := (.conflictDup 4 6 6 8)
theorem t144184_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,11,8,0,3,2] [] [] t144184 = true := by
  decide +kernel
def t144183 : CertTree := (.branch false t177189 [(6,t177190),(8,t177191)])
theorem t144183_ok : checkTreeNode 12 85 12 [1,6,11,4,10,9,0,8,0,3,2] [] [] t144183 = true := by
  dsimp only [t144183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177189_ok,t177190_ok,t177191_ok]
  decide +kernel
def t144182 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144182_ok : checkTreeNode 12 85 12 [1,6,0,4,10,9,0,8,0,3,2] [11] [] t144182 = true := by
  decide +kernel
def t144181 : CertTree := (.conflictDup 1 3 8 11)
theorem t144181_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,0,8,11,3,2] [] [] t144181 = true := by
  decide +kernel
def t144180 : CertTree := (.conflictDup 1 4 5 7)
theorem t144180_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,11,8,0,3,2] [] [] t144180 = true := by
  decide +kernel
def t144179 : CertTree := (.conflictDup 1 4 4 6)
theorem t144179_ok : checkTreeNode 12 85 12 [1,6,10,4,11,9,0,8,0,3,2] [] [] t144179 = true := by
  decide +kernel
def t144178 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144178_ok : checkTreeNode 12 85 12 [1,6,10,4,0,9,0,8,0,3,2] [11] [] t144178 = true := by
  decide +kernel
def t144177 : CertTree := (.branch false t177186 [(2,t177187),(5,t177188)])
theorem t144177_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,10,8,11,3,2] [] [] t144177 = true := by
  dsimp only [t144177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177186_ok,t177187_ok,t177188_ok]
  decide +kernel
def t144176 : CertTree := (.branch false t177183 [(2,t177184),(8,t177185)])
theorem t144176_ok : checkTreeNode 12 85 12 [1,6,0,4,9,11,10,8,0,3,2] [] [] t144176 = true := by
  dsimp only [t144176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177183_ok,t177184_ok,t177185_ok]
  decide +kernel
def t144175 : CertTree := (.conflictDup 0 3 6 8)
theorem t144175_ok : checkTreeNode 12 85 12 [1,6,11,4,9,0,10,8,0,3,2] [] [] t144175 = true := by
  decide +kernel
def t144174 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t144174_ok : checkTreeNode 12 85 12 [1,6,0,4,9,0,10,8,0,3,2] [11] [] t144174 = true := by
  decide +kernel
def t144173 : CertTree := (.conflictDup 4 6 7 9)
theorem t144173_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,0,8,11,3,2] [] [] t144173 = true := by
  decide +kernel
def t144172 : CertTree := (.conflictDup 4 6 6 8)
theorem t144172_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,11,8,0,3,2] [] [] t144172 = true := by
  decide +kernel
def t144171 : CertTree := (.branch false t177180 [(6,t177181),(8,t177182)])
theorem t144171_ok : checkTreeNode 12 85 12 [1,6,11,4,9,10,0,8,0,3,2] [] [] t144171 = true := by
  dsimp only [t144171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177180_ok,t177181_ok,t177182_ok]
  decide +kernel
def t144170 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t144170_ok : checkTreeNode 12 85 12 [1,6,0,4,9,10,0,8,0,3,2] [11] [] t144170 = true := by
  decide +kernel
def t144169 : CertTree := (.conflictDup 0 3 8 11)
theorem t144169_ok : checkTreeNode 12 85 12 [1,6,9,4,0,0,10,8,11,3,2] [] [] t144169 = true := by
  decide +kernel
def t144168 : CertTree := (.branch false t177177 [(4,t177178),(8,t177179)])
theorem t144168_ok : checkTreeNode 12 85 12 [1,6,9,4,0,11,10,8,0,3,2] [] [] t144168 = true := by
  dsimp only [t144168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177177_ok,t177178_ok,t177179_ok]
  decide +kernel
def t144167 : CertTree := (.conflictDup 1 3 3 5)
theorem t144167_ok : checkTreeNode 12 85 12 [1,6,9,4,11,0,10,8,0,3,2] [] [] t144167 = true := by
  decide +kernel
def t144166 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t144166_ok : checkTreeNode 12 85 12 [1,6,9,4,0,0,10,8,0,3,2] [11] [] t144166 = true := by
  decide +kernel
def t144165 : CertTree := (.conflictDup 0 3 8 11)
theorem t144165_ok : checkTreeNode 12 85 12 [1,6,9,4,0,10,0,8,11,3,2] [] [] t144165 = true := by
  decide +kernel
def t144164 : CertTree := (.conflictDup 1 4 6 8)
theorem t144164_ok : checkTreeNode 12 85 12 [1,6,9,4,0,10,11,8,0,3,2] [] [] t144164 = true := by
  decide +kernel
def t144163 : CertTree := (.conflictDup 1 3 3 5)
theorem t144163_ok : checkTreeNode 12 85 12 [1,6,9,4,11,10,0,8,0,3,2] [] [] t144163 = true := by
  decide +kernel
def t144162 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t144162_ok : checkTreeNode 12 85 12 [1,6,9,4,0,10,0,8,0,3,2] [11] [] t144162 = true := by
  decide +kernel
def t105501 : CertTree := (.conflictDup 0 3 8 11)
theorem t105501_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,0,9,10,3,2] [] [] t105501 = true := by
  decide +kernel
def t105500 : CertTree := (.branch false t144633 [(3,t144634),(5,t144635),(8,t144636)])
theorem t105500_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,10,9,0,3,2] [] [] t105500 = true := by
  dsimp only [t105500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144633_ok,t144634_ok,t144635_ok,t144636_ok]
  decide +kernel
def t105499 : CertTree := (.conflictDup 1 3 4 6)
theorem t105499_ok : checkTreeNode 12 85 11 [1,6,8,0,4,10,0,9,0,3,2] [] [] t105499 = true := by
  decide +kernel
def t105498 : CertTree := (.conflictDup 1 3 3 5)
theorem t105498_ok : checkTreeNode 12 85 11 [1,6,8,10,4,0,0,9,0,3,2] [] [] t105498 = true := by
  decide +kernel
def t105497 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t105497_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,0,9,0,3,2] [10] [] t105497 = true := by
  decide +kernel
def t105496 : CertTree := (.conflictDup 0 3 8 11)
theorem t105496_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,9,0,10,3,2] [] [] t105496 = true := by
  decide +kernel
def t105495 : CertTree := (.branch false t144629 [(3,t144630),(5,t144631),(8,t144632)])
theorem t105495_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,9,10,0,3,2] [] [] t105495 = true := by
  dsimp only [t105495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144629_ok,t144630_ok,t144631_ok,t144632_ok]
  decide +kernel
def t105494 : CertTree := (.conflictDup 1 3 4 6)
theorem t105494_ok : checkTreeNode 12 85 11 [1,6,8,0,4,10,9,0,0,3,2] [] [] t105494 = true := by
  decide +kernel
def t105493 : CertTree := (.conflictDup 1 3 3 5)
theorem t105493_ok : checkTreeNode 12 85 11 [1,6,8,10,4,0,9,0,0,3,2] [] [] t105493 = true := by
  decide +kernel
def t105492 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t105492_ok : checkTreeNode 12 85 11 [1,6,8,0,4,0,9,0,0,3,2] [10] [] t105492 = true := by
  decide +kernel
def t105491 : CertTree := (.conflictDup 0 3 8 11)
theorem t105491_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,0,0,10,3,2] [] [] t105491 = true := by
  decide +kernel
def t105490 : CertTree := (.branch false t144625 [(3,t144626),(6,t144627),(8,t144628)])
theorem t105490_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,0,10,0,3,2] [] [] t105490 = true := by
  dsimp only [t105490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144625_ok,t144626_ok,t144627_ok,t144628_ok]
  decide +kernel
def t105489 : CertTree := (.branch false t144621 [(3,t144622),(7,t144623),(8,t144624)])
theorem t105489_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,10,0,0,3,2] [] [] t105489 = true := by
  dsimp only [t105489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144621_ok,t144622_ok,t144623_ok,t144624_ok]
  decide +kernel
def t105488 : CertTree := (.conflictDup 1 3 3 5)
theorem t105488_ok : checkTreeNode 12 85 11 [1,6,8,10,4,9,0,0,0,3,2] [] [] t105488 = true := by
  decide +kernel
def t105487 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t105487_ok : checkTreeNode 12 85 11 [1,6,8,0,4,9,0,0,0,3,2] [10] [] t105487 = true := by
  decide +kernel
def t105233 : CertTree := (.advance 8 10 t144217)
theorem t105233_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,10,8,3,2] [] [] t105233 = true := by
  dsimp only [t105233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144217_ok]
  decide +kernel
def t105232 : CertTree := (.advance 8 10 t144216)
theorem t105232_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,9,0,8,3,2] [] [] t105232 = true := by
  dsimp only [t105232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144216_ok]
  decide +kernel
def t105231 : CertTree := (.dual 2 [(1,p 0x10840631820c6),(1,p 0x8420318c)] [])
theorem t105231_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,9,0,8,3,2] [] [] t105231 = true := by
  decide +kernel
def t105230 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t105230_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,9,0,8,3,2] [] [] t105230 = true := by
  decide +kernel
def t105229 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t105229_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,0,8,3,2] [10] [] t105229 = true := by
  decide +kernel
def t105228 : CertTree := (.advance 8 10 t144215)
theorem t105228_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,10,8,3,2] [] [] t105228 = true := by
  dsimp only [t105228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144215_ok]
  decide +kernel
def t105227 : CertTree := (.advance 8 10 t144214)
theorem t105227_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,10,0,8,3,2] [] [] t105227 = true := by
  dsimp only [t105227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144214_ok]
  decide +kernel
def t105226 : CertTree := (.dual 2 [(1,p 0x44739c20c6),(1,p 0x2239ce)] [])
theorem t105226_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,0,0,8,3,2] [] [] t105226 = true := by
  decide +kernel
def t105225 : CertTree := (.dual 10000 [(833,p 0x5d120e61a3148),(1667,p 0x4cf1ce61a3148),(1667,p 0x89e39cc)] [])
theorem t105225_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,0,0,8,3,2] [] [] t105225 = true := by
  decide +kernel
def t105224 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t105224_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,0,8,3,2] [10] [] t105224 = true := by
  decide +kernel
def t105223 : CertTree := (.branch false t144210 [(2,t144211),(4,t144212),(5,t144213)])
theorem t105223_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,10,8,9,3,2] [] [] t105223 = true := by
  dsimp only [t105223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144210_ok,t144211_ok,t144212_ok,t144213_ok]
  decide +kernel
def t105222 : CertTree := (.branch false t144206 [(2,t144207),(4,t144208),(6,t144209)])
theorem t105222_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,0,8,9,3,2] [] [] t105222 = true := by
  dsimp only [t105222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144206_ok,t144207_ok,t144208_ok,t144209_ok]
  decide +kernel
def t105221 : CertTree := (.conflictDup 3 5 8 11)
theorem t105221_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,0,8,9,3,2] [] [] t105221 = true := by
  decide +kernel
def t105220 : CertTree := (.conflictDup 2 4 8 11)
theorem t105220_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,0,8,9,3,2] [] [] t105220 = true := by
  decide +kernel
def t105219 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t105219_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,0,8,9,3,2] [10] [] t105219 = true := by
  decide +kernel
def t105218 : CertTree := (.branch false t144202 [(2,t144203),(4,t144204),(5,t144205)])
theorem t105218_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,8,10,3,2] [] [] t105218 = true := by
  dsimp only [t105218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144202_ok,t144203_ok,t144204_ok,t144205_ok]
  decide +kernel
def t105217 : CertTree := (.branch false t144198 [(2,t144199),(4,t144200),(8,t144201)])
theorem t105217_ok : checkTreeNode 12 85 11 [1,6,0,4,0,10,9,8,0,3,2] [] [] t105217 = true := by
  dsimp only [t105217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144198_ok,t144199_ok,t144200_ok,t144201_ok]
  decide +kernel
def t105216 : CertTree := (.branch false t144194 [(2,t144195),(5,t144196),(8,t144197)])
theorem t105216_ok : checkTreeNode 12 85 11 [1,6,0,4,10,0,9,8,0,3,2] [] [] t105216 = true := by
  dsimp only [t105216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144194_ok,t144195_ok,t144196_ok,t144197_ok]
  decide +kernel
def t105215 : CertTree := (.conflictDup 0 3 6 8)
theorem t105215_ok : checkTreeNode 12 85 11 [1,6,10,4,0,0,9,8,0,3,2] [] [] t105215 = true := by
  decide +kernel
def t105214 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t105214_ok : checkTreeNode 12 85 11 [1,6,0,4,0,0,9,8,0,3,2] [10] [] t105214 = true := by
  decide +kernel
def t105213 : CertTree := (.branch false t144190 [(2,t144191),(4,t144192),(6,t144193)])
theorem t105213_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,8,10,3,2] [] [] t105213 = true := by
  dsimp only [t105213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144190_ok,t144191_ok,t144192_ok,t144193_ok]
  decide +kernel
def t105212 : CertTree := (.branch false t144186 [(2,t144187),(4,t144188),(8,t144189)])
theorem t105212_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,10,8,0,3,2] [] [] t105212 = true := by
  dsimp only [t105212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144186_ok,t144187_ok,t144188_ok,t144189_ok]
  decide +kernel
def t105211 : CertTree := (.branch false t144182 [(2,t144183),(6,t144184),(8,t144185)])
theorem t105211_ok : checkTreeNode 12 85 11 [1,6,0,4,10,9,0,8,0,3,2] [] [] t105211 = true := by
  dsimp only [t105211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144182_ok,t144183_ok,t144184_ok,t144185_ok]
  decide +kernel
def t105210 : CertTree := (.branch false t144178 [(4,t144179),(6,t144180),(8,t144181)])
theorem t105210_ok : checkTreeNode 12 85 11 [1,6,10,4,0,9,0,8,0,3,2] [] [] t105210 = true := by
  dsimp only [t105210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144178_ok,t144179_ok,t144180_ok,t144181_ok]
  decide +kernel
def t105209 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t105209_ok : checkTreeNode 12 85 11 [1,6,0,4,0,9,0,8,0,3,2] [10] [] t105209 = true := by
  decide +kernel
def t105208 : CertTree := (.conflictDup 3 5 8 10)
theorem t105208_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,0,8,10,3,2] [] [] t105208 = true := by
  decide +kernel
def t105207 : CertTree := (.branch false t144174 [(2,t144175),(5,t144176),(8,t144177)])
theorem t105207_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,10,8,0,3,2] [] [] t105207 = true := by
  dsimp only [t105207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144174_ok,t144175_ok,t144176_ok,t144177_ok]
  decide +kernel
def t105206 : CertTree := (.branch false t144170 [(2,t144171),(6,t144172),(8,t144173)])
theorem t105206_ok : checkTreeNode 12 85 11 [1,6,0,4,9,10,0,8,0,3,2] [] [] t105206 = true := by
  dsimp only [t105206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144170_ok,t144171_ok,t144172_ok,t144173_ok]
  decide +kernel
def t105205 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t105205_ok : checkTreeNode 12 85 11 [1,6,10,4,9,0,0,8,0,3,2] [] [] t105205 = true := by
  decide +kernel
def t105204 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t105204_ok : checkTreeNode 12 85 11 [1,6,0,4,9,0,0,8,0,3,2] [10] [] t105204 = true := by
  decide +kernel
def t105203 : CertTree := (.conflictDup 1 3 8 11)
theorem t105203_ok : checkTreeNode 12 85 11 [1,6,9,4,0,0,0,8,10,3,2] [] [] t105203 = true := by
  decide +kernel
def t105202 : CertTree := (.branch false t144166 [(4,t144167),(5,t144168),(8,t144169)])
theorem t105202_ok : checkTreeNode 12 85 11 [1,6,9,4,0,0,10,8,0,3,2] [] [] t105202 = true := by
  dsimp only [t105202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144166_ok,t144167_ok,t144168_ok,t144169_ok]
  decide +kernel
def t105201 : CertTree := (.branch false t144162 [(4,t144163),(6,t144164),(8,t144165)])
theorem t105201_ok : checkTreeNode 12 85 11 [1,6,9,4,0,10,0,8,0,3,2] [] [] t105201 = true := by
  dsimp only [t105201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144162_ok,t144163_ok,t144164_ok,t144165_ok]
  decide +kernel
def t105200 : CertTree := (.dual 3 [(1,p 0xb4a489e318a)] [])
theorem t105200_ok : checkTreeNode 12 85 11 [1,6,9,4,10,0,0,8,0,3,2] [] [] t105200 = true := by
  decide +kernel
def t105199 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t105199_ok : checkTreeNode 12 85 11 [1,6,9,4,0,0,0,8,0,3,2] [10] [] t105199 = true := by
  decide +kernel
def t67659 : CertTree := (.conflictDup 1 3 8 11)
theorem t67659_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,0,0,9,3,2] [] [] t67659 = true := by
  decide +kernel
def t67658 : CertTree := (.branch false t105497 [(3,t105498),(5,t105499),(6,t105500),(8,t105501)])
theorem t67658_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,0,9,0,3,2] [] [] t67658 = true := by
  dsimp only [t67658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105497_ok,t105498_ok,t105499_ok,t105500_ok,t105501_ok]
  decide +kernel
def t67657 : CertTree := (.branch false t105492 [(3,t105493),(5,t105494),(7,t105495),(8,t105496)])
theorem t67657_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,9,0,0,3,2] [] [] t67657 = true := by
  dsimp only [t67657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105492_ok,t105493_ok,t105494_ok,t105495_ok,t105496_ok]
  decide +kernel
def t67656 : CertTree := (.branch false t105487 [(3,t105488),(6,t105489),(7,t105490),(8,t105491)])
theorem t67656_ok : checkTreeNode 12 85 10 [1,6,8,0,4,9,0,0,0,3,2] [] [] t67656 = true := by
  dsimp only [t67656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105487_ok,t105488_ok,t105489_ok,t105490_ok,t105491_ok]
  decide +kernel
def t67655 : CertTree := (.dual 6 [(1,p 0x175d14473143188)] [])
theorem t67655_ok : checkTreeNode 12 85 10 [1,6,8,9,4,0,0,0,0,3,2] [] [] t67655 = true := by
  decide +kernel
def t67654 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t67654_ok : checkTreeNode 12 85 10 [1,6,8,0,4,0,0,0,0,3,2] [9] [] t67654 = true := by
  decide +kernel
def t67375 : CertTree := (.dual 10002 [(833,p 0x2679a314824418820c2),(834,p 0x2279a294824418820c2),(4166,p 0x79a294a)] [])
theorem t67375_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,9,8,3,2] [] [] t67375 = true := by
  decide +kernel
def t67374 : CertTree := (.branch false t105229 [(2,t105230),(4,t105231),(5,t105232),(7,t105233)])
theorem t67374_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,9,0,8,3,2] [] [] t67374 = true := by
  dsimp only [t67374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105229_ok,t105230_ok,t105231_ok,t105232_ok,t105233_ok]
  decide +kernel
def t67373 : CertTree := (.branch false t105224 [(2,t105225),(4,t105226),(6,t105227),(7,t105228)])
theorem t67373_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,0,0,8,3,2] [] [] t67373 = true := by
  dsimp only [t67373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105224_ok,t105225_ok,t105226_ok,t105227_ok,t105228_ok]
  decide +kernel
def t67372 : CertTree := (.conflictDup 3 5 8 11)
theorem t67372_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,0,0,8,3,2] [] [] t67372 = true := by
  decide +kernel
def t67371 : CertTree := (.conflictDup 2 4 8 11)
theorem t67371_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,0,0,8,3,2] [] [] t67371 = true := by
  decide +kernel
def t67370 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t67370_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,0,8,3,2] [9] [] t67370 = true := by
  decide +kernel
def t67369 : CertTree := (.branch false t105219 [(2,t105220),(4,t105221),(5,t105222),(6,t105223)])
theorem t67369_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,8,9,3,2] [] [] t67369 = true := by
  dsimp only [t67369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105219_ok,t105220_ok,t105221_ok,t105222_ok,t105223_ok]
  decide +kernel
def t67368 : CertTree := (.branch false t105214 [(2,t105215),(4,t105216),(5,t105217),(8,t105218)])
theorem t67368_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,9,8,0,3,2] [] [] t67368 = true := by
  dsimp only [t67368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105214_ok,t105215_ok,t105216_ok,t105217_ok,t105218_ok]
  decide +kernel
def t67367 : CertTree := (.branch false t105209 [(2,t105210),(4,t105211),(6,t105212),(8,t105213)])
theorem t67367_ok : checkTreeNode 12 85 10 [1,6,0,4,0,9,0,8,0,3,2] [] [] t67367 = true := by
  dsimp only [t67367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105209_ok,t105210_ok,t105211_ok,t105212_ok,t105213_ok]
  decide +kernel
def t67366 : CertTree := (.branch false t105204 [(2,t105205),(5,t105206),(6,t105207),(8,t105208)])
theorem t67366_ok : checkTreeNode 12 85 10 [1,6,0,4,9,0,0,8,0,3,2] [] [] t67366 = true := by
  dsimp only [t67366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105204_ok,t105205_ok,t105206_ok,t105207_ok,t105208_ok]
  decide +kernel
def t67365 : CertTree := (.branch false t105199 [(4,t105200),(5,t105201),(6,t105202),(8,t105203)])
theorem t67365_ok : checkTreeNode 12 85 10 [1,6,9,4,0,0,0,8,0,3,2] [] [] t67365 = true := by
  dsimp only [t67365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105199_ok,t105200_ok,t105201_ok,t105202_ok,t105203_ok]
  decide +kernel
def t67364 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t67364_ok : checkTreeNode 12 85 10 [1,6,0,4,0,0,0,8,0,3,2] [9] [] t67364 = true := by
  decide +kernel
def t36389 : CertTree := (.branch false t67654 [(3,t67655),(5,t67656),(6,t67657),(7,t67658),(8,t67659)])
theorem t36389_ok : checkTreeNode 12 85 9 [1,6,8,0,4,0,0,0,0,3,2] [] [] t36389 = true := by
  dsimp only [t36389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67654_ok,t67655_ok,t67656_ok,t67657_ok,t67658_ok,t67659_ok]
  decide +kernel
def t36388 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t36388_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,0,0,0,3,2] [8] [] t36388 = true := by
  decide +kernel
def t36251 : CertTree := (.branch false t67370 [(2,t67371),(4,t67372),(5,t67373),(6,t67374),(7,t67375)])
theorem t36251_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,0,8,3,2] [] [] t36251 = true := by
  dsimp only [t36251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67370_ok,t67371_ok,t67372_ok,t67373_ok,t67374_ok,t67375_ok]
  decide +kernel
def t36250 : CertTree := (.branch false t67364 [(2,t67365),(4,t67366),(5,t67367),(6,t67368),(8,t67369)])
theorem t36250_ok : checkTreeNode 12 85 9 [1,6,0,4,0,0,0,8,0,3,2] [] [] t36250 = true := by
  dsimp only [t36250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67364_ok,t67365_ok,t67366_ok,t67367_ok,t67368_ok,t67369_ok]
  decide +kernel
end Pure12L85
