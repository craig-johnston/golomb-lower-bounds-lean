import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210663 : CertTree := (.conflictDup 3 7 7 11)
theorem t210663_ok : checkTreeNode 12 85 17 [1,9,15,8,4,14,3,16,6,5,2] [] [] t210663 = true := by
  decide +kernel
def t210662 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210662_ok : checkTreeNode 12 85 17 [1,9,15,8,4,14,3,0,6,5,2] [16] [] t210662 = true := by
  decide +kernel
def t209555 : CertTree := (.conflictDup 3 6 7 11)
theorem t209555_ok : checkTreeNode 12 85 16 [1,9,0,8,4,15,3,14,6,5,2] [] [] t209555 = true := by
  decide +kernel
def t209554 : CertTree := (.conflictDup 2 5 7 11)
theorem t209554_ok : checkTreeNode 12 85 16 [1,9,15,8,4,0,3,14,6,5,2] [] [] t209554 = true := by
  decide +kernel
def t209553 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t209553_ok : checkTreeNode 12 85 16 [1,9,0,8,4,0,3,14,6,5,2] [15] [] t209553 = true := by
  decide +kernel
def t209552 : CertTree := (.conflictDup 3 6 7 10)
theorem t209552_ok : checkTreeNode 12 85 16 [1,9,0,8,4,14,3,15,6,5,2] [] [] t209552 = true := by
  decide +kernel
def t209551 : CertTree := (.branch false t210662 [(7,t210663)])
theorem t209551_ok : checkTreeNode 12 85 16 [1,9,15,8,4,14,3,0,6,5,2] [] [] t209551 = true := by
  dsimp only [t209551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210662_ok,t210663_ok]
  decide +kernel
def t209550 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209550_ok : checkTreeNode 12 85 16 [1,9,0,8,4,14,3,0,6,5,2] [15] [] t209550 = true := by
  decide +kernel
def t209549 : CertTree := (.conflictDup 2 5 7 10)
theorem t209549_ok : checkTreeNode 12 85 16 [1,9,14,8,4,0,3,15,6,5,2] [] [] t209549 = true := by
  decide +kernel
def t209548 : CertTree := (.conflictDup 2 4 4 7)
theorem t209548_ok : checkTreeNode 12 85 16 [1,9,14,8,4,15,3,0,6,5,2] [] [] t209548 = true := by
  decide +kernel
def t209547 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209547_ok : checkTreeNode 12 85 16 [1,9,14,8,4,0,3,0,6,5,2] [15] [] t209547 = true := by
  decide +kernel
def t209546 : CertTree := (.conflictDup 2 5 7 10)
theorem t209546_ok : checkTreeNode 12 85 16 [1,8,12,10,4,0,3,15,6,5,2] [] [] t209546 = true := by
  decide +kernel
def t209545 : CertTree := (.conflictDup 2 4 4 7)
theorem t209545_ok : checkTreeNode 12 85 16 [1,8,12,10,4,15,3,0,6,5,2] [] [] t209545 = true := by
  decide +kernel
def t209544 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209544_ok : checkTreeNode 12 85 16 [1,8,12,10,4,0,3,0,6,5,2] [15] [] t209544 = true := by
  decide +kernel
def t205768 : CertTree := (.branch false t209553 [(2,t209554),(5,t209555)])
theorem t205768_ok : checkTreeNode 12 85 15 [1,9,0,8,4,0,3,14,6,5,2] [] [] t205768 = true := by
  dsimp only [t205768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209553_ok,t209554_ok,t209555_ok]
  decide +kernel
def t205767 : CertTree := (.branch false t209550 [(2,t209551),(7,t209552)])
theorem t205767_ok : checkTreeNode 12 85 15 [1,9,0,8,4,14,3,0,6,5,2] [] [] t205767 = true := by
  dsimp only [t205767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209550_ok,t209551_ok,t209552_ok]
  decide +kernel
def t205766 : CertTree := (.branch false t209547 [(5,t209548),(7,t209549)])
theorem t205766_ok : checkTreeNode 12 85 15 [1,9,14,8,4,0,3,0,6,5,2] [] [] t205766 = true := by
  dsimp only [t205766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209547_ok,t209548_ok,t209549_ok]
  decide +kernel
def t205765 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t205765_ok : checkTreeNode 12 85 15 [1,9,0,8,4,0,3,0,6,5,2] [14] [] t205765 = true := by
  decide +kernel
def t205764 : CertTree := (.conflictDup 2 4 7 9)
theorem t205764_ok : checkTreeNode 12 85 15 [1,9,8,12,4,0,3,14,6,5,2] [] [] t205764 = true := by
  decide +kernel
def t205763 : CertTree := (.conflictDup 1 3 5 7)
theorem t205763_ok : checkTreeNode 12 85 15 [1,9,8,12,4,14,3,0,6,5,2] [] [] t205763 = true := by
  decide +kernel
def t205762 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205762_ok : checkTreeNode 12 85 15 [1,9,8,12,4,0,3,0,6,5,2] [14] [] t205762 = true := by
  decide +kernel
def t205761 : CertTree := (.branch false t209544 [(5,t209545),(7,t209546)])
theorem t205761_ok : checkTreeNode 12 85 15 [1,8,12,10,4,0,3,0,6,5,2] [] [] t205761 = true := by
  dsimp only [t205761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209544_ok,t209545_ok,t209546_ok]
  decide +kernel
def t205760 : CertTree := (.conflictDup 1 4 6 11)
theorem t205760_ok : checkTreeNode 12 85 15 [1,8,10,12,4,0,3,14,6,5,2] [] [] t205760 = true := by
  decide +kernel
def t205759 : CertTree := (.conflictDup 1 3 4 6)
theorem t205759_ok : checkTreeNode 12 85 15 [1,8,10,12,4,14,3,0,6,5,2] [] [] t205759 = true := by
  decide +kernel
def t205758 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205758_ok : checkTreeNode 12 85 15 [1,8,10,12,4,0,3,0,6,5,2] [14] [] t205758 = true := by
  decide +kernel
def t195793 : CertTree := (.branch false t205765 [(2,t205766),(5,t205767),(7,t205768)])
theorem t195793_ok : checkTreeNode 12 85 14 [1,9,0,8,4,0,3,0,6,5,2] [] [] t195793 = true := by
  dsimp only [t195793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205765_ok,t205766_ok,t205767_ok,t205768_ok]
  decide +kernel
def t195792 : CertTree := (.branch false t205762 [(5,t205763),(7,t205764)])
theorem t195792_ok : checkTreeNode 12 85 14 [1,9,8,12,4,0,3,0,6,5,2] [] [] t195792 = true := by
  dsimp only [t195792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205762_ok,t205763_ok,t205764_ok]
  decide +kernel
def t195791 : CertTree := (.advance 3 5 t205761)
theorem t195791_ok : checkTreeNode 12 85 14 [1,8,12,10,4,0,3,0,6,5,2] [] [] t195791 = true := by
  dsimp only [t195791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205761_ok]
  decide +kernel
def t195790 : CertTree := (.branch false t205758 [(5,t205759),(7,t205760)])
theorem t195790_ok : checkTreeNode 12 85 14 [1,8,10,12,4,0,3,0,6,5,2] [] [] t195790 = true := by
  dsimp only [t195790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205758_ok,t205759_ok,t205760_ok]
  decide +kernel
def t195789 : CertTree := (.conflictDup 5 7 8 10)
theorem t195789_ok : checkTreeNode 12 85 14 [1,8,0,6,4,13,3,12,11,5,2] [] [] t195789 = true := by
  decide +kernel
def t195788 : CertTree := (.conflictDup 0 4 7 10)
theorem t195788_ok : checkTreeNode 12 85 14 [1,8,13,6,4,0,3,12,11,5,2] [] [] t195788 = true := by
  decide +kernel
def t195787 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195787_ok : checkTreeNode 12 85 14 [1,8,0,6,4,0,3,12,11,5,2] [13] [] t195787 = true := by
  decide +kernel
def t195786 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t195786_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,3,13,12,5,2] [] [] t195786 = true := by
  decide +kernel
def t195785 : CertTree := (.conflictDup 2 4 8 11)
theorem t195785_ok : checkTreeNode 12 85 14 [1,8,13,6,4,11,3,0,12,5,2] [] [] t195785 = true := by
  decide +kernel
def t195784 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195784_ok : checkTreeNode 12 85 14 [1,8,0,6,4,11,3,0,12,5,2] [13] [] t195784 = true := by
  decide +kernel
def t175267 : CertTree := (.advance 8 11 t195793)
theorem t175267_ok : checkTreeNode 12 85 13 [1,9,0,8,4,0,3,0,6,5,2] [] [] t175267 = true := by
  dsimp only [t175267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195793_ok]
  decide +kernel
def t175266 : CertTree := (.conflictDup 0 3 7 9)
theorem t175266_ok : checkTreeNode 12 85 13 [1,9,8,0,4,0,3,12,6,5,2] [] [] t175266 = true := by
  decide +kernel
def t175265 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t175265_ok : checkTreeNode 12 85 13 [1,9,8,0,4,12,3,0,6,5,2] [] [] t175265 = true := by
  decide +kernel
def t175264 : CertTree := (.advance 8 11 t195792)
theorem t175264_ok : checkTreeNode 12 85 13 [1,9,8,12,4,0,3,0,6,5,2] [] [] t175264 = true := by
  dsimp only [t175264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195792_ok]
  decide +kernel
def t175263 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175263_ok : checkTreeNode 12 85 13 [1,9,8,0,4,0,3,0,6,5,2] [12] [] t175263 = true := by
  decide +kernel
def t175262 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t175262_ok : checkTreeNode 12 85 13 [1,8,0,10,4,0,3,12,6,5,2] [] [] t175262 = true := by
  decide +kernel
def t175261 : CertTree := (.dual 2 [(1,p 0x44841c18c6),(1,p 0x18c6)] [])
theorem t175261_ok : checkTreeNode 12 85 13 [1,8,0,10,4,12,3,0,6,5,2] [] [] t175261 = true := by
  decide +kernel
def t175260 : CertTree := (.advance 8 11 t195791)
theorem t175260_ok : checkTreeNode 12 85 13 [1,8,12,10,4,0,3,0,6,5,2] [] [] t175260 = true := by
  dsimp only [t175260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195791_ok]
  decide +kernel
def t175259 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175259_ok : checkTreeNode 12 85 13 [1,8,0,10,4,0,3,0,6,5,2] [12] [] t175259 = true := by
  decide +kernel
def t175258 : CertTree := (.conflictDup 1 3 7 9)
theorem t175258_ok : checkTreeNode 12 85 13 [1,8,10,0,4,0,3,12,6,5,2] [] [] t175258 = true := by
  decide +kernel
def t175257 : CertTree := (.conflictDup 0 3 4 7)
theorem t175257_ok : checkTreeNode 12 85 13 [1,8,10,0,4,12,3,0,6,5,2] [] [] t175257 = true := by
  decide +kernel
def t175256 : CertTree := (.advance 8 11 t195790)
theorem t175256_ok : checkTreeNode 12 85 13 [1,8,10,12,4,0,3,0,6,5,2] [] [] t175256 = true := by
  dsimp only [t175256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195790_ok]
  decide +kernel
def t175255 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175255_ok : checkTreeNode 12 85 13 [1,8,10,0,4,0,3,0,6,5,2] [12] [] t175255 = true := by
  decide +kernel
def t175254 : CertTree := (.conflictDup 0 3 8 11)
theorem t175254_ok : checkTreeNode 12 85 13 [1,10,8,0,4,0,3,6,12,5,2] [] [] t175254 = true := by
  decide +kernel
def t175253 : CertTree := (.conflictDup 0 3 4 7)
theorem t175253_ok : checkTreeNode 12 85 13 [1,10,8,0,4,12,3,6,0,5,2] [] [] t175253 = true := by
  decide +kernel
def t175252 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t175252_ok : checkTreeNode 12 85 13 [1,10,8,12,4,0,3,6,0,5,2] [] [] t175252 = true := by
  decide +kernel
def t175251 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175251_ok : checkTreeNode 12 85 13 [1,10,8,0,4,0,3,6,0,5,2] [12] [] t175251 = true := by
  decide +kernel
def t175250 : CertTree := (.branch false t195787 [(2,t195788),(5,t195789)])
theorem t175250_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,3,12,11,5,2] [] [] t175250 = true := by
  dsimp only [t175250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195787_ok,t195788_ok,t195789_ok]
  decide +kernel
def t175249 : CertTree := (.conflictDup 4 6 8 10)
theorem t175249_ok : checkTreeNode 12 85 13 [1,8,0,6,4,12,3,0,11,5,2] [] [] t175249 = true := by
  decide +kernel
def t175248 : CertTree := (.conflictDup 2 4 8 11)
theorem t175248_ok : checkTreeNode 12 85 13 [1,8,12,6,4,0,3,0,11,5,2] [] [] t175248 = true := by
  decide +kernel
def t175247 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175247_ok : checkTreeNode 12 85 13 [1,8,0,6,4,0,3,0,11,5,2] [12] [] t175247 = true := by
  decide +kernel
def t175246 : CertTree := (.branch false t195784 [(2,t195785),(7,t195786)])
theorem t175246_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,3,0,12,5,2] [] [] t175246 = true := by
  dsimp only [t175246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195784_ok,t195785_ok,t195786_ok]
  decide +kernel
def t175245 : CertTree := (.conflictDup 4 6 6 8)
theorem t175245_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,3,12,0,5,2] [] [] t175245 = true := by
  decide +kernel
def t175244 : CertTree := (.conflictDup 2 4 4 7)
theorem t175244_ok : checkTreeNode 12 85 13 [1,8,12,6,4,11,3,0,0,5,2] [] [] t175244 = true := by
  decide +kernel
def t175243 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175243_ok : checkTreeNode 12 85 13 [1,8,0,6,4,11,3,0,0,5,2] [12] [] t175243 = true := by
  decide +kernel
def t175242 : CertTree := (.conflictDup 1 3 8 11)
theorem t175242_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,3,0,12,5,2] [] [] t175242 = true := by
  decide +kernel
def t175241 : CertTree := (.dual 16 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x5cb4a04a4e4483143988)] [])
theorem t175241_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,3,12,0,5,2] [] [] t175241 = true := by
  decide +kernel
def t175240 : CertTree := (.conflictDup 1 3 4 7)
theorem t175240_ok : checkTreeNode 12 85 13 [1,8,11,6,4,12,3,0,0,5,2] [] [] t175240 = true := by
  decide +kernel
def t175239 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t175239_ok : checkTreeNode 12 85 13 [1,8,11,6,4,0,3,0,0,5,2] [12] [] t175239 = true := by
  decide +kernel
def t175238 : CertTree := (.dual 6 [(1,p 0x44831458a41842082102)] [])
theorem t175238_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,3,8,12,5,2] [] [] t175238 = true := by
  decide +kernel
def t175237 : CertTree := (.conflictDup 1 3 5 7)
theorem t175237_ok : checkTreeNode 12 85 13 [1,9,6,0,4,12,3,8,0,5,2] [] [] t175237 = true := by
  decide +kernel
def t175236 : CertTree := (.conflictDup 0 3 3 5)
theorem t175236_ok : checkTreeNode 12 85 13 [1,9,6,12,4,0,3,8,0,5,2] [] [] t175236 = true := by
  decide +kernel
def t175235 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t175235_ok : checkTreeNode 12 85 13 [1,9,6,0,4,0,3,8,0,5,2] [12] [] t175235 = true := by
  decide +kernel
def t175234 : CertTree := (.conflictDup 4 6 8 10)
theorem t175234_ok : checkTreeNode 12 85 13 [1,8,6,0,4,12,3,10,11,5,2] [] [] t175234 = true := by
  decide +kernel
def t175233 : CertTree := (.conflictDup 2 4 8 11)
theorem t175233_ok : checkTreeNode 12 85 13 [1,8,6,12,4,0,3,10,11,5,2] [] [] t175233 = true := by
  decide +kernel
def t175232 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t175232_ok : checkTreeNode 12 85 13 [1,8,6,0,4,0,3,10,11,5,2] [12] [] t175232 = true := by
  decide +kernel
def t141552 : CertTree := (.advance 3 5 t175267)
theorem t141552_ok : checkTreeNode 12 85 12 [1,9,0,8,4,0,3,0,6,5,2] [] [] t141552 = true := by
  dsimp only [t141552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175267_ok]
  decide +kernel
def t141551 : CertTree := (.branch false t175263 [(3,t175264),(5,t175265),(7,t175266)])
theorem t141551_ok : checkTreeNode 12 85 12 [1,9,8,0,4,0,3,0,6,5,2] [] [] t141551 = true := by
  dsimp only [t141551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175263_ok,t175264_ok,t175265_ok,t175266_ok]
  decide +kernel
def t141550 : CertTree := (.branch false t175259 [(2,t175260),(5,t175261),(7,t175262)])
theorem t141550_ok : checkTreeNode 12 85 12 [1,8,0,10,4,0,3,0,6,5,2] [] [] t141550 = true := by
  dsimp only [t141550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175259_ok,t175260_ok,t175261_ok,t175262_ok]
  decide +kernel
def t141549 : CertTree := (.branch false t175255 [(3,t175256),(5,t175257),(7,t175258)])
theorem t141549_ok : checkTreeNode 12 85 12 [1,8,10,0,4,0,3,0,6,5,2] [] [] t141549 = true := by
  dsimp only [t141549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175255_ok,t175256_ok,t175257_ok,t175258_ok]
  decide +kernel
def t141548 : CertTree := (.branch false t175251 [(3,t175252),(5,t175253),(8,t175254)])
theorem t141548_ok : checkTreeNode 12 85 12 [1,10,8,0,4,0,3,6,0,5,2] [] [] t141548 = true := by
  dsimp only [t141548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175251_ok,t175252_ok,t175253_ok,t175254_ok]
  decide +kernel
def t141547 : CertTree := (.branch false t175247 [(2,t175248),(5,t175249),(7,t175250)])
theorem t141547_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,3,0,11,5,2] [] [] t141547 = true := by
  dsimp only [t141547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175247_ok,t175248_ok,t175249_ok,t175250_ok]
  decide +kernel
def t141546 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t141546_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,3,11,0,5,2] [] [] t141546 = true := by
  decide +kernel
def t141545 : CertTree := (.branch false t175243 [(2,t175244),(7,t175245),(8,t175246)])
theorem t141545_ok : checkTreeNode 12 85 12 [1,8,0,6,4,11,3,0,0,5,2] [] [] t141545 = true := by
  dsimp only [t141545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175243_ok,t175244_ok,t175245_ok,t175246_ok]
  decide +kernel
def t141544 : CertTree := (.branch false t175239 [(5,t175240),(7,t175241),(8,t175242)])
theorem t141544_ok : checkTreeNode 12 85 12 [1,8,11,6,4,0,3,0,0,5,2] [] [] t141544 = true := by
  dsimp only [t141544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175239_ok,t175240_ok,t175241_ok,t175242_ok]
  decide +kernel
def t141543 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141543_ok : checkTreeNode 12 85 12 [1,8,0,6,4,0,3,0,0,5,2] [11] [] t141543 = true := by
  decide +kernel
def t141542 : CertTree := (.branch false t175235 [(3,t175236),(5,t175237),(8,t175238)])
theorem t141542_ok : checkTreeNode 12 85 12 [1,9,6,0,4,0,3,8,0,5,2] [] [] t141542 = true := by
  dsimp only [t141542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175235_ok,t175236_ok,t175237_ok,t175238_ok]
  decide +kernel
def t141541 : CertTree := (.branch false t175232 [(3,t175233),(5,t175234)])
theorem t141541_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,3,10,11,5,2] [] [] t141541 = true := by
  dsimp only [t141541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175232_ok,t175233_ok,t175234_ok]
  decide +kernel
def t141540 : CertTree := (.conflictDup 1 3 5 7)
theorem t141540_ok : checkTreeNode 12 85 12 [1,8,6,0,4,11,3,10,0,5,2] [] [] t141540 = true := by
  decide +kernel
def t141539 : CertTree := (.conflictDup 0 3 3 5)
theorem t141539_ok : checkTreeNode 12 85 12 [1,8,6,11,4,0,3,10,0,5,2] [] [] t141539 = true := by
  decide +kernel
def t141538 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t141538_ok : checkTreeNode 12 85 12 [1,8,6,0,4,0,3,10,0,5,2] [11] [] t141538 = true := by
  decide +kernel
def t102613 : CertTree := (.conflictDup 6 8 8 11)
theorem t102613_ok : checkTreeNode 12 85 11 [1,0,9,8,4,0,3,10,6,5,2] [] [] t102613 = true := by
  decide +kernel
def t102612 : CertTree := (.conflictDup 5 7 8 11)
theorem t102612_ok : checkTreeNode 12 85 11 [1,0,9,8,4,10,3,0,6,5,2] [] [] t102612 = true := by
  decide +kernel
def t102611 : CertTree := (.conflictDup 0 2 8 10)
theorem t102611_ok : checkTreeNode 12 85 11 [1,10,9,8,4,0,3,0,6,5,2] [] [] t102611 = true := by
  decide +kernel
def t102610 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t102610_ok : checkTreeNode 12 85 11 [1,0,9,8,4,0,3,0,6,5,2] [10] [] t102610 = true := by
  decide +kernel
def t102609 : CertTree := (.advance 8 10 t141552)
theorem t102609_ok : checkTreeNode 12 85 11 [1,9,0,8,4,0,3,0,6,5,2] [] [] t102609 = true := by
  dsimp only [t102609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141552_ok]
  decide +kernel
def t102608 : CertTree := (.advance 8 10 t141551)
theorem t102608_ok : checkTreeNode 12 85 11 [1,9,8,0,4,0,3,0,6,5,2] [] [] t102608 = true := by
  dsimp only [t102608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141551_ok]
  decide +kernel
def t102607 : CertTree := (.conflictDup 6 8 8 11)
theorem t102607_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,3,10,6,5,2] [] [] t102607 = true := by
  decide +kernel
def t102606 : CertTree := (.conflictDup 5 7 8 11)
theorem t102606_ok : checkTreeNode 12 85 11 [1,8,0,0,4,10,3,0,6,5,2] [] [] t102606 = true := by
  decide +kernel
def t102605 : CertTree := (.advance 8 10 t141550)
theorem t102605_ok : checkTreeNode 12 85 11 [1,8,0,10,4,0,3,0,6,5,2] [] [] t102605 = true := by
  dsimp only [t102605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141550_ok]
  decide +kernel
def t102604 : CertTree := (.advance 8 10 t141549)
theorem t102604_ok : checkTreeNode 12 85 11 [1,8,10,0,4,0,3,0,6,5,2] [] [] t102604 = true := by
  dsimp only [t102604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141549_ok]
  decide +kernel
def t102603 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102603_ok : checkTreeNode 12 85 11 [1,8,0,0,4,0,3,0,6,5,2] [10] [] t102603 = true := by
  decide +kernel
def t102602 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102602_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,3,6,10,5,2] [] [] t102602 = true := by
  decide +kernel
def t102601 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d261292911c83162882)] [])
theorem t102601_ok : checkTreeNode 12 85 11 [1,0,8,0,4,10,3,6,0,5,2] [] [] t102601 = true := by
  decide +kernel
def t102600 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t102600_ok : checkTreeNode 12 85 11 [1,0,8,10,4,0,3,6,0,5,2] [] [] t102600 = true := by
  decide +kernel
def t102599 : CertTree := (.advance 0 2 t141548)
theorem t102599_ok : checkTreeNode 12 85 11 [1,10,8,0,4,0,3,6,0,5,2] [] [] t102599 = true := by
  dsimp only [t102599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141548_ok]
  decide +kernel
def t102598 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t102598_ok : checkTreeNode 12 85 11 [1,0,8,0,4,0,3,6,0,5,2] [10] [] t102598 = true := by
  decide +kernel
def t102597 : CertTree := (.branch false t141543 [(2,t141544),(5,t141545),(7,t141546),(8,t141547)])
theorem t102597_ok : checkTreeNode 12 85 11 [1,8,0,6,4,0,3,0,0,5,2] [] [] t102597 = true := by
  dsimp only [t102597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141543_ok,t141544_ok,t141545_ok,t141546_ok,t141547_ok]
  decide +kernel
def t102596 : CertTree := (.advance 6 8 t141542)
theorem t102596_ok : checkTreeNode 12 85 11 [1,9,6,0,4,0,3,8,0,5,2] [] [] t102596 = true := by
  dsimp only [t102596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141542_ok]
  decide +kernel
def t102595 : CertTree := (.conflictDup 0 3 8 10)
theorem t102595_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,3,0,10,5,2] [] [] t102595 = true := by
  decide +kernel
def t102594 : CertTree := (.branch false t141538 [(3,t141539),(5,t141540),(8,t141541)])
theorem t102594_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,3,10,0,5,2] [] [] t102594 = true := by
  dsimp only [t102594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141538_ok,t141539_ok,t141540_ok,t141541_ok]
  decide +kernel
def t102593 : CertTree := (.conflictDup 1 3 4 6)
theorem t102593_ok : checkTreeNode 12 85 11 [1,8,6,0,4,10,3,0,0,5,2] [] [] t102593 = true := by
  decide +kernel
def t102592 : CertTree := (.conflictDup 1 3 3 5)
theorem t102592_ok : checkTreeNode 12 85 11 [1,8,6,10,4,0,3,0,0,5,2] [] [] t102592 = true := by
  decide +kernel
def t102591 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102591_ok : checkTreeNode 12 85 11 [1,8,6,0,4,0,3,0,0,5,2] [10] [] t102591 = true := by
  decide +kernel
def t64635 : CertTree := (.conflictDup 3 5 6 8)
theorem t64635_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,3,9,6,5,2] [] [] t64635 = true := by
  decide +kernel
def t64634 : CertTree := (.conflictDup 4 6 8 11)
theorem t64634_ok : checkTreeNode 12 85 10 [1,0,0,8,4,9,3,0,6,5,2] [] [] t64634 = true := by
  decide +kernel
def t64633 : CertTree := (.branch false t102610 [(1,t102611),(5,t102612),(7,t102613)])
theorem t64633_ok : checkTreeNode 12 85 10 [1,0,9,8,4,0,3,0,6,5,2] [] [] t64633 = true := by
  dsimp only [t64633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102610_ok,t102611_ok,t102612_ok,t102613_ok]
  decide +kernel
def t64632 : CertTree := (.advance 0 2 t102609)
theorem t64632_ok : checkTreeNode 12 85 10 [1,9,0,8,4,0,3,0,6,5,2] [] [] t64632 = true := by
  dsimp only [t64632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102609_ok]
  decide +kernel
def t64631 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t64631_ok : checkTreeNode 12 85 10 [1,0,0,8,4,0,3,0,6,5,2] [9] [] t64631 = true := by
  decide +kernel
def t64630 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64630_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,3,9,6,5,2] [] [] t64630 = true := by
  decide +kernel
def t64629 : CertTree := (.conflictDup 4 6 8 11)
theorem t64629_ok : checkTreeNode 12 85 10 [1,0,8,0,4,9,3,0,6,5,2] [] [] t64629 = true := by
  decide +kernel
def t64628 : CertTree := (.conflictDup 3 5 8 11)
theorem t64628_ok : checkTreeNode 12 85 10 [1,0,8,9,4,0,3,0,6,5,2] [] [] t64628 = true := by
  decide +kernel
def t64627 : CertTree := (.advance 0 2 t102608)
theorem t64627_ok : checkTreeNode 12 85 10 [1,9,8,0,4,0,3,0,6,5,2] [] [] t64627 = true := by
  dsimp only [t64627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102608_ok]
  decide +kernel
def t64626 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64626_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,3,0,6,5,2] [9] [] t64626 = true := by
  decide +kernel
def t64625 : CertTree := (.branch false t102603 [(2,t102604),(3,t102605),(5,t102606),(7,t102607)])
theorem t64625_ok : checkTreeNode 12 85 10 [1,8,0,0,4,0,3,0,6,5,2] [] [] t64625 = true := by
  dsimp only [t64625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102603_ok,t102604_ok,t102605_ok,t102606_ok,t102607_ok]
  decide +kernel
def t64624 : CertTree := (.branch false t102598 [(1,t102599),(3,t102600),(5,t102601),(8,t102602)])
theorem t64624_ok : checkTreeNode 12 85 10 [1,0,8,0,4,0,3,6,0,5,2] [] [] t64624 = true := by
  dsimp only [t64624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102598_ok,t102599_ok,t102600_ok,t102601_ok,t102602_ok]
  decide +kernel
def t64623 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t64623_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,3,9,8,5,2] [] [] t64623 = true := by
  decide +kernel
def t64622 : CertTree := (.conflictDup 4 6 8 10)
theorem t64622_ok : checkTreeNode 12 85 10 [1,0,0,6,4,9,3,0,8,5,2] [] [] t64622 = true := by
  decide +kernel
def t64621 : CertTree := (.conflictDup 2 4 8 11)
theorem t64621_ok : checkTreeNode 12 85 10 [1,0,9,6,4,0,3,0,8,5,2] [] [] t64621 = true := by
  decide +kernel
def t64620 : CertTree := (.conflictDup 0 2 3 5)
theorem t64620_ok : checkTreeNode 12 85 10 [1,9,0,6,4,0,3,0,8,5,2] [] [] t64620 = true := by
  decide +kernel
def t64619 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t64619_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,3,0,8,5,2] [9] [] t64619 = true := by
  decide +kernel
def t64618 : CertTree := (.advance 3 5 t102597)
theorem t64618_ok : checkTreeNode 12 85 10 [1,8,0,6,4,0,3,0,0,5,2] [] [] t64618 = true := by
  dsimp only [t64618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102597_ok]
  decide +kernel
def t64617 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64617_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,9,8,5,2] [] [] t64617 = true := by
  decide +kernel
def t64616 : CertTree := (.conflictDup 4 6 8 10)
theorem t64616_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,3,0,8,5,2] [] [] t64616 = true := by
  decide +kernel
def t64615 : CertTree := (.conflictDup 2 4 8 11)
theorem t64615_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,3,0,8,5,2] [] [] t64615 = true := by
  decide +kernel
def t64614 : CertTree := (.conflictDup 1 3 8 11)
theorem t64614_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,3,0,8,5,2] [] [] t64614 = true := by
  decide +kernel
def t64613 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64613_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,0,8,5,2] [9] [] t64613 = true := by
  decide +kernel
def t64612 : CertTree := (.dual 9999 [(278,p 0x890628d1483122082),(833,p 0x88e628d1483122082),(278,p 0x88e628b14830e1882),(555,p 0x1e318a14840e1882)] [])
theorem t64612_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,8,9,5,2] [] [] t64612 = true := by
  decide +kernel
def t64611 : CertTree := (.dual 10000 [(577,p 0x5cb4a05a4e2d2616929120831a3082),(192,p 0x172d2812938d10830e1882),(1731,p 0xa1082)] [])
theorem t64611_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,3,8,0,5,2] [] [] t64611 = true := by
  decide +kernel
def t64610 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64610_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,3,8,0,5,2] [] [] t64610 = true := by
  decide +kernel
def t64609 : CertTree := (.advance 0 2 t102596)
theorem t64609_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,3,8,0,5,2] [] [] t64609 = true := by
  dsimp only [t64609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102596_ok]
  decide +kernel
def t64608 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64608_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,3,8,0,5,2] [9] [] t64608 = true := by
  decide +kernel
def t64607 : CertTree := (.dual 10005 [(417,p 0x2e5a0e2d061682911c831a3082),(833,p 0x890838b10830e1882),(625,p 0x22420e14840e1882)] [])
theorem t64607_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,3,0,9,5,2] [] [] t64607 = true := by
  decide +kernel
def t64606 : CertTree := (.conflictDup 4 6 6 8)
theorem t64606_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,3,9,0,5,2] [] [] t64606 = true := by
  decide +kernel
def t64605 : CertTree := (.conflictDup 2 4 4 7)
theorem t64605_ok : checkTreeNode 12 85 10 [1,0,6,9,4,8,3,0,0,5,2] [] [] t64605 = true := by
  decide +kernel
def t64604 : CertTree := (.conflictDup 1 3 4 7)
theorem t64604_ok : checkTreeNode 12 85 10 [1,9,6,0,4,8,3,0,0,5,2] [] [] t64604 = true := by
  decide +kernel
def t64603 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t64603_ok : checkTreeNode 12 85 10 [1,0,6,0,4,8,3,0,0,5,2] [9] [] t64603 = true := by
  decide +kernel
def t64602 : CertTree := (.branch false t102591 [(3,t102592),(5,t102593),(7,t102594),(8,t102595)])
theorem t64602_ok : checkTreeNode 12 85 10 [1,8,6,0,4,0,3,0,0,5,2] [] [] t64602 = true := by
  dsimp only [t64602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102591_ok,t102592_ok,t102593_ok,t102594_ok,t102595_ok]
  decide +kernel
def t34605 : CertTree := (.conflictDup 6 8 8 10)
theorem t34605_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,3,8,6,5,2] [] [] t34605 = true := by
  decide +kernel
def t34604 : CertTree := (.conflictDup 5 7 8 10)
theorem t34604_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,3,0,6,5,2] [] [] t34604 = true := by
  decide +kernel
def t34603 : CertTree := (.branch false t64631 [(1,t64632),(2,t64633),(5,t64634),(7,t64635)])
theorem t34603_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,3,0,6,5,2] [] [] t34603 = true := by
  dsimp only [t34603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64631_ok,t64632_ok,t64633_ok,t64634_ok,t64635_ok]
  decide +kernel
def t34602 : CertTree := (.branch false t64626 [(1,t64627),(3,t64628),(5,t64629),(7,t64630)])
theorem t34602_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,3,0,6,5,2] [] [] t34602 = true := by
  dsimp only [t34602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64626_ok,t64627_ok,t64628_ok,t64629_ok,t64630_ok]
  decide +kernel
def t34601 : CertTree := (.advance 0 2 t64625)
theorem t34601_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,3,0,6,5,2] [] [] t34601 = true := by
  dsimp only [t34601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64625_ok]
  decide +kernel
def t34600 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34600_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,3,0,6,5,2] [8] [] t34600 = true := by
  decide +kernel
def t34599 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t34599_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,3,6,8,5,2] [] [] t34599 = true := by
  decide +kernel
def t34598 : CertTree := (.dual 9998 [(385,p 0xb96940b49c5a4c2525227962882),(384,p 0xb96940b49c5a4c2525226962882),(385,p 0x1238a1082),(1538,p 0x38a1082)] [])
theorem t34598_ok : checkTreeNode 12 85 9 [1,0,0,0,4,8,3,6,0,5,2] [] [] t34598 = true := by
  decide +kernel
def t34597 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34597_ok : checkTreeNode 12 85 9 [1,0,0,8,4,0,3,6,0,5,2] [] [] t34597 = true := by
  decide +kernel
def t34596 : CertTree := (.advance 6 8 t64624)
theorem t34596_ok : checkTreeNode 12 85 9 [1,0,8,0,4,0,3,6,0,5,2] [] [] t34596 = true := by
  dsimp only [t34596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64624_ok]
  decide +kernel
def t34595 : CertTree := (.conflictDup 0 2 6 8)
theorem t34595_ok : checkTreeNode 12 85 9 [1,8,0,0,4,0,3,6,0,5,2] [] [] t34595 = true := by
  decide +kernel
def t34594 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t34594_ok : checkTreeNode 12 85 9 [1,0,0,0,4,0,3,6,0,5,2] [8] [] t34594 = true := by
  decide +kernel
def t34593 : CertTree := (.branch false t64619 [(1,t64620),(2,t64621),(5,t64622),(7,t64623)])
theorem t34593_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,3,0,8,5,2] [] [] t34593 = true := by
  dsimp only [t34593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64619_ok,t64620_ok,t64621_ok,t64622_ok,t64623_ok]
  decide +kernel
def t34592 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34592_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,3,8,0,5,2] [] [] t34592 = true := by
  decide +kernel
def t34591 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t34591_ok : checkTreeNode 12 85 9 [1,0,0,6,4,8,3,0,0,5,2] [] [] t34591 = true := by
  decide +kernel
def t34590 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t34590_ok : checkTreeNode 12 85 9 [1,0,8,6,4,0,3,0,0,5,2] [] [] t34590 = true := by
  decide +kernel
def t34589 : CertTree := (.advance 0 2 t64618)
theorem t34589_ok : checkTreeNode 12 85 9 [1,8,0,6,4,0,3,0,0,5,2] [] [] t34589 = true := by
  dsimp only [t34589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64618_ok]
  decide +kernel
def t34588 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t34588_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,3,0,0,5,2] [8] [] t34588 = true := by
  decide +kernel
def t34587 : CertTree := (.branch false t64613 [(1,t64614),(3,t64615),(5,t64616),(7,t64617)])
theorem t34587_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,0,8,5,2] [] [] t34587 = true := by
  dsimp only [t34587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64613_ok,t64614_ok,t64615_ok,t64616_ok,t64617_ok]
  decide +kernel
def t34586 : CertTree := (.branch false t64608 [(1,t64609),(3,t64610),(5,t64611),(8,t64612)])
theorem t34586_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,8,0,5,2] [] [] t34586 = true := by
  dsimp only [t34586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64608_ok,t64609_ok,t64610_ok,t64611_ok,t64612_ok]
  decide +kernel
def t34585 : CertTree := (.branch false t64603 [(1,t64604),(3,t64605),(7,t64606),(8,t64607)])
theorem t34585_ok : checkTreeNode 12 85 9 [1,0,6,0,4,8,3,0,0,5,2] [] [] t34585 = true := by
  dsimp only [t34585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64603_ok,t64604_ok,t64605_ok,t64606_ok,t64607_ok]
  decide +kernel
def t34584 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t34584_ok : checkTreeNode 12 85 9 [1,0,6,8,4,0,3,0,0,5,2] [] [] t34584 = true := by
  decide +kernel
def t34583 : CertTree := (.advance 0 2 t64602)
theorem t34583_ok : checkTreeNode 12 85 9 [1,8,6,0,4,0,3,0,0,5,2] [] [] t34583 = true := by
  dsimp only [t34583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64602_ok]
  decide +kernel
def t34582 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34582_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,3,0,0,5,2] [8] [] t34582 = true := by
  decide +kernel
def t17509 : CertTree := (.branch false t34600 [(1,t34601),(2,t34602),(3,t34603),(5,t34604),(7,t34605)])
theorem t17509_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,3,0,6,5,2] [] [] t17509 = true := by
  dsimp only [t17509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34600_ok,t34601_ok,t34602_ok,t34603_ok,t34604_ok,t34605_ok]
  decide +kernel
def t17508 : CertTree := (.branch false t34594 [(1,t34595),(2,t34596),(3,t34597),(5,t34598),(8,t34599)])
theorem t17508_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,3,6,0,5,2] [] [] t17508 = true := by
  dsimp only [t17508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34594_ok,t34595_ok,t34596_ok,t34597_ok,t34598_ok,t34599_ok]
  decide +kernel
def t17507 : CertTree := (.branch false t34588 [(1,t34589),(2,t34590),(5,t34591),(7,t34592),(8,t34593)])
theorem t17507_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,3,0,0,5,2] [] [] t17507 = true := by
  dsimp only [t17507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34588_ok,t34589_ok,t34590_ok,t34591_ok,t34592_ok,t34593_ok]
  decide +kernel
def t17506 : CertTree := (.branch false t34582 [(1,t34583),(3,t34584),(5,t34585),(7,t34586),(8,t34587)])
theorem t17506_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,3,0,0,5,2] [] [] t17506 = true := by
  dsimp only [t17506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34582_ok,t34583_ok,t34584_ok,t34585_ok,t34586_ok,t34587_ok]
  decide +kernel
def t8164 : CertTree := (.advance 9 11 t17509)
theorem t8164_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,0,6,5,2] [] [] t8164 = true := by
  dsimp only [t8164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17509_ok]
  decide +kernel
def t8163 : CertTree := (.advance 9 11 t17508)
theorem t8163_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,6,0,5,2] [] [] t8163 = true := by
  dsimp only [t8163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17508_ok]
  decide +kernel
def t8162 : CertTree := (.dual 10007 [(364,p 0x175cb41c5a0c2d052289e3882),(91,p 0x175c941c420c21051e58e1882),(90,p 0x5d121071e38e1882),(1122,p 0x5d121071638e1882),(91,p 0x5d121071638a1082),(121,p 0x421010840a1082)] [])
theorem t8162_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,3,0,0,5,2] [] [] t8162 = true := by
  decide +kernel
def t8161 : CertTree := (.advance 9 11 t17507)
theorem t8161_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,3,0,0,5,2] [] [] t8161 = true := by
  dsimp only [t8161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17507_ok]
  decide +kernel
def t8160 : CertTree := (.advance 9 11 t17506)
theorem t8160_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,3,0,0,5,2] [] [] t8160 = true := by
  dsimp only [t8160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17506_ok]
  decide +kernel
def t8159 : CertTree := (.conflictDup 0 2 9 11)
theorem t8159_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,3,0,0,5,2] [] [] t8159 = true := by
  decide +kernel
def t8158 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t8158_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,3,0,0,5,2] [6] [] t8158 = true := by
  decide +kernel
def t3092 : CertTree := (.dual 48 [(2,p 0xbaeb96838941889e6962882),(1,p 0xbaeb92838841879a5922082),(2,p 0xbaeb90838841879a4922082),(3,p 0x5d744841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t3092_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,3,0,0,0,2] [5] [] t3092 = true := by
  decide +kernel
def t3091 : CertTree := (.branch false t8158 [(1,t8159),(2,t8160),(3,t8161),(5,t8162),(7,t8163),(8,t8164)])
theorem t3091_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,0,0,5,2] [] [] t3091 = true := by
  dsimp only [t3091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8158_ok,t8159_ok,t8160_ok,t8161_ok,t8162_ok,t8163_ok,t8164_ok]
  decide +kernel
end Pure12L85
