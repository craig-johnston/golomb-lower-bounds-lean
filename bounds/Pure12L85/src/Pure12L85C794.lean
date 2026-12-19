import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208936 : CertTree := (.conflictDup 1 3 8 10)
theorem t208936_ok : checkTreeNode 12 85 16 [1,3,15,12,5,8,6,10,11,7,2] [] [] t208936 = true := by
  decide +kernel
def t208935 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208935_ok : checkTreeNode 12 85 16 [1,3,0,12,5,8,6,10,11,7,2] [15] [] t208935 = true := by
  decide +kernel
def t204121 : CertTree := (.conflictDup 4 7 8 11)
theorem t204121_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,12,6,9,14,2] [] [] t204121 = true := by
  decide +kernel
def t204120 : CertTree := (.conflictDup 3 6 6 9)
theorem t204120_ok : checkTreeNode 12 85 15 [1,3,7,14,5,8,12,6,9,0,2] [] [] t204120 = true := by
  decide +kernel
def t204119 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t204119_ok : checkTreeNode 12 85 15 [1,3,7,0,5,8,12,6,9,0,2] [14] [] t204119 = true := by
  decide +kernel
def t204118 : CertTree := (.branch false t208935 [(2,t208936)])
theorem t204118_ok : checkTreeNode 12 85 15 [1,3,0,12,5,8,6,10,11,7,2] [] [] t204118 = true := by
  dsimp only [t204118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208935_ok,t208936_ok]
  decide +kernel
def t204117 : CertTree := (.conflictDup 1 4 7 9)
theorem t204117_ok : checkTreeNode 12 85 15 [1,3,8,13,5,0,6,14,10,7,2] [] [] t204117 = true := by
  decide +kernel
def t204116 : CertTree := (.conflictDup 4 6 8 11)
theorem t204116_ok : checkTreeNode 12 85 15 [1,3,8,13,5,14,6,0,10,7,2] [] [] t204116 = true := by
  decide +kernel
def t204115 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t204115_ok : checkTreeNode 12 85 15 [1,3,8,13,5,0,6,0,10,7,2] [14] [] t204115 = true := by
  decide +kernel
def t204114 : CertTree := (.conflictDup 5 7 8 10)
theorem t204114_ok : checkTreeNode 12 85 15 [1,3,8,0,5,14,6,10,13,7,2] [] [] t204114 = true := by
  decide +kernel
def t204113 : CertTree := (.conflictDup 2 4 8 11)
theorem t204113_ok : checkTreeNode 12 85 15 [1,3,8,14,5,0,6,10,13,7,2] [] [] t204113 = true := by
  decide +kernel
def t204112 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t204112_ok : checkTreeNode 12 85 15 [1,3,8,0,5,0,6,10,13,7,2] [14] [] t204112 = true := by
  decide +kernel
def t204111 : CertTree := (.conflictDup 4 7 7 9)
theorem t204111_ok : checkTreeNode 12 85 15 [1,3,8,0,5,13,6,10,14,7,2] [] [] t204111 = true := by
  decide +kernel
def t204110 : CertTree := (.conflictDup 3 5 5 7)
theorem t204110_ok : checkTreeNode 12 85 15 [1,3,8,14,5,13,6,10,0,7,2] [] [] t204110 = true := by
  decide +kernel
def t204109 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t204109_ok : checkTreeNode 12 85 15 [1,3,8,0,5,13,6,10,0,7,2] [14] [] t204109 = true := by
  decide +kernel
def t204108 : CertTree := (.conflictDup 2 4 8 10)
theorem t204108_ok : checkTreeNode 12 85 15 [1,3,8,13,5,0,6,10,14,7,2] [] [] t204108 = true := by
  decide +kernel
def t204107 : CertTree := (.conflictDup 0 5 5 8)
theorem t204107_ok : checkTreeNode 12 85 15 [1,3,8,13,5,14,6,10,0,7,2] [] [] t204107 = true := by
  decide +kernel
def t204106 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t204106_ok : checkTreeNode 12 85 15 [1,3,8,13,5,0,6,10,0,7,2] [14] [] t204106 = true := by
  decide +kernel
def t192575 : CertTree := (.conflictDup 6 8 9 11)
theorem t192575_ok : checkTreeNode 12 85 14 [1,3,7,0,5,12,9,6,8,13,2] [] [] t192575 = true := by
  decide +kernel
def t192574 : CertTree := (.conflictDup 1 4 6 9)
theorem t192574_ok : checkTreeNode 12 85 14 [1,3,7,13,5,12,9,6,8,0,2] [] [] t192574 = true := by
  decide +kernel
def t192573 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192573_ok : checkTreeNode 12 85 14 [1,3,7,0,5,12,9,6,8,0,2] [13] [] t192573 = true := by
  decide +kernel
def t192572 : CertTree := (.conflictDup 7 9 9 11)
theorem t192572_ok : checkTreeNode 12 85 14 [1,3,7,0,5,12,8,6,9,13,2] [] [] t192572 = true := by
  decide +kernel
def t192571 : CertTree := (.conflictDup 1 4 6 9)
theorem t192571_ok : checkTreeNode 12 85 14 [1,3,7,13,5,12,8,6,9,0,2] [] [] t192571 = true := by
  decide +kernel
def t192570 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192570_ok : checkTreeNode 12 85 14 [1,3,7,0,5,12,8,6,9,0,2] [13] [] t192570 = true := by
  decide +kernel
def t192569 : CertTree := (.branch false t204119 [(3,t204120),(9,t204121)])
theorem t192569_ok : checkTreeNode 12 85 14 [1,3,7,0,5,8,12,6,9,0,2] [] [] t192569 = true := by
  dsimp only [t192569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204119_ok,t204120_ok,t204121_ok]
  decide +kernel
def t192568 : CertTree := (.conflictDup 1 4 7 11)
theorem t192568_ok : checkTreeNode 12 85 14 [1,3,13,12,5,10,6,8,11,7,2] [] [] t192568 = true := by
  decide +kernel
def t192567 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t192567_ok : checkTreeNode 12 85 14 [1,3,0,12,5,10,6,8,11,7,2] [13] [] t192567 = true := by
  decide +kernel
def t192566 : CertTree := (.advance 5 7 t204118)
theorem t192566_ok : checkTreeNode 12 85 14 [1,3,0,12,5,8,6,10,11,7,2] [] [] t192566 = true := by
  dsimp only [t192566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204118_ok]
  decide +kernel
def t192565 : CertTree := (.conflictDup 6 8 8 11)
theorem t192565_ok : checkTreeNode 12 85 14 [1,3,8,0,5,0,6,13,10,7,2] [] [] t192565 = true := by
  decide +kernel
def t192564 : CertTree := (.conflictDup 5 7 8 11)
theorem t192564_ok : checkTreeNode 12 85 14 [1,3,8,0,5,13,6,0,10,7,2] [] [] t192564 = true := by
  decide +kernel
def t192563 : CertTree := (.branch false t204115 [(5,t204116),(7,t204117)])
theorem t192563_ok : checkTreeNode 12 85 14 [1,3,8,13,5,0,6,0,10,7,2] [] [] t192563 = true := by
  dsimp only [t192563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204115_ok,t204116_ok,t204117_ok]
  decide +kernel
def t192562 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t192562_ok : checkTreeNode 12 85 14 [1,3,8,0,5,0,6,0,10,7,2] [13] [] t192562 = true := by
  decide +kernel
def t192561 : CertTree := (.branch false t204112 [(3,t204113),(5,t204114)])
theorem t192561_ok : checkTreeNode 12 85 14 [1,3,8,0,5,0,6,10,13,7,2] [] [] t192561 = true := by
  dsimp only [t192561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204112_ok,t204113_ok,t204114_ok]
  decide +kernel
def t192560 : CertTree := (.branch false t204109 [(3,t204110),(8,t204111)])
theorem t192560_ok : checkTreeNode 12 85 14 [1,3,8,0,5,13,6,10,0,7,2] [] [] t192560 = true := by
  dsimp only [t192560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204109_ok,t204110_ok,t204111_ok]
  decide +kernel
def t192559 : CertTree := (.branch false t204106 [(5,t204107),(8,t204108)])
theorem t192559_ok : checkTreeNode 12 85 14 [1,3,8,13,5,0,6,10,0,7,2] [] [] t192559 = true := by
  dsimp only [t192559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204106_ok,t204107_ok,t204108_ok]
  decide +kernel
def t192558 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t192558_ok : checkTreeNode 12 85 14 [1,3,8,0,5,0,6,10,0,7,2] [13] [] t192558 = true := by
  decide +kernel
def t192557 : CertTree := (.conflictDup 5 7 9 11)
theorem t192557_ok : checkTreeNode 12 85 14 [1,3,8,0,5,9,6,10,7,13,2] [] [] t192557 = true := by
  decide +kernel
def t192556 : CertTree := (.conflictDup 0 4 5 8)
theorem t192556_ok : checkTreeNode 12 85 14 [1,3,8,13,5,9,6,10,7,0,2] [] [] t192556 = true := by
  decide +kernel
def t192555 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t192555_ok : checkTreeNode 12 85 14 [1,3,8,0,5,9,6,10,7,0,2] [13] [] t192555 = true := by
  decide +kernel
def t169060 : CertTree := (.conflictDup 7 9 9 11)
theorem t169060_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,9,6,8,12,2] [] [] t169060 = true := by
  decide +kernel
def t169059 : CertTree := (.branch false t192573 [(3,t192574),(9,t192575)])
theorem t169059_ok : checkTreeNode 12 85 13 [1,3,7,0,5,12,9,6,8,0,2] [] [] t169059 = true := by
  dsimp only [t169059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192573_ok,t192574_ok,t192575_ok]
  decide +kernel
def t169058 : CertTree := (.conflictDup 0 4 6 9)
theorem t169058_ok : checkTreeNode 12 85 13 [1,3,7,12,5,0,9,6,8,0,2] [] [] t169058 = true := by
  decide +kernel
def t169057 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169057_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,9,6,8,0,2] [12] [] t169057 = true := by
  decide +kernel
def t169056 : CertTree := (.conflictDup 6 8 9 11)
theorem t169056_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,8,6,9,12,2] [] [] t169056 = true := by
  decide +kernel
def t169055 : CertTree := (.branch false t192570 [(3,t192571),(9,t192572)])
theorem t169055_ok : checkTreeNode 12 85 13 [1,3,7,0,5,12,8,6,9,0,2] [] [] t169055 = true := by
  dsimp only [t169055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192570_ok,t192571_ok,t192572_ok]
  decide +kernel
def t169054 : CertTree := (.conflictDup 0 4 6 9)
theorem t169054_ok : checkTreeNode 12 85 13 [1,3,7,12,5,0,8,6,9,0,2] [] [] t169054 = true := by
  decide +kernel
def t169053 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169053_ok : checkTreeNode 12 85 13 [1,3,7,0,5,0,8,6,9,0,2] [12] [] t169053 = true := by
  decide +kernel
def t169052 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t169052_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,0,6,9,12,2] [] [] t169052 = true := by
  decide +kernel
def t169051 : CertTree := (.advance 4 6 t192569)
theorem t169051_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,12,6,9,0,2] [] [] t169051 = true := by
  dsimp only [t169051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192569_ok]
  decide +kernel
def t169050 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t169050_ok : checkTreeNode 12 85 13 [1,3,7,12,5,8,0,6,9,0,2] [] [] t169050 = true := by
  decide +kernel
def t169049 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t169049_ok : checkTreeNode 12 85 13 [1,3,7,0,5,8,0,6,9,0,2] [12] [] t169049 = true := by
  decide +kernel
def t169048 : CertTree := (.conflictDup 1 5 7 11)
theorem t169048_ok : checkTreeNode 12 85 13 [1,3,10,11,5,0,6,12,8,7,2] [] [] t169048 = true := by
  decide +kernel
def t169047 : CertTree := (.conflictDup 4 6 8 11)
theorem t169047_ok : checkTreeNode 12 85 13 [1,3,10,11,5,12,6,0,8,7,2] [] [] t169047 = true := by
  decide +kernel
def t169046 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t169046_ok : checkTreeNode 12 85 13 [1,3,10,11,5,0,6,0,8,7,2] [12] [] t169046 = true := by
  decide +kernel
def t169045 : CertTree := (.conflictDup 4 6 8 10)
theorem t169045_ok : checkTreeNode 12 85 13 [1,3,0,11,5,12,6,8,10,7,2] [] [] t169045 = true := by
  decide +kernel
def t169044 : CertTree := (.conflictDup 0 4 7 11)
theorem t169044_ok : checkTreeNode 12 85 13 [1,3,12,11,5,0,6,8,10,7,2] [] [] t169044 = true := by
  decide +kernel
def t169043 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169043_ok : checkTreeNode 12 85 13 [1,3,0,11,5,0,6,8,10,7,2] [12] [] t169043 = true := by
  decide +kernel
def t169042 : CertTree := (.branch false t192567 [(2,t192568)])
theorem t169042_ok : checkTreeNode 12 85 13 [1,3,0,12,5,10,6,8,11,7,2] [] [] t169042 = true := by
  dsimp only [t169042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192567_ok,t192568_ok]
  decide +kernel
def t169041 : CertTree := (.conflictDup 0 3 5 7)
theorem t169041_ok : checkTreeNode 12 85 13 [1,3,12,0,5,10,6,8,11,7,2] [] [] t169041 = true := by
  decide +kernel
def t169040 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169040_ok : checkTreeNode 12 85 13 [1,3,0,0,5,10,6,8,11,7,2] [12] [] t169040 = true := by
  decide +kernel
def t169039 : CertTree := (.conflictDup 5 7 8 10)
theorem t169039_ok : checkTreeNode 12 85 13 [1,3,0,10,5,12,6,8,11,7,2] [] [] t169039 = true := by
  decide +kernel
def t169038 : CertTree := (.conflictDup 0 4 7 10)
theorem t169038_ok : checkTreeNode 12 85 13 [1,3,12,10,5,0,6,8,11,7,2] [] [] t169038 = true := by
  decide +kernel
def t169037 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169037_ok : checkTreeNode 12 85 13 [1,3,0,10,5,0,6,8,11,7,2] [12] [] t169037 = true := by
  decide +kernel
def t169036 : CertTree := (.conflictDup 3 6 6 9)
theorem t169036_ok : checkTreeNode 12 85 13 [1,3,0,10,5,11,6,8,12,7,2] [] [] t169036 = true := by
  decide +kernel
def t169035 : CertTree := (.conflictDup 1 4 5 8)
theorem t169035_ok : checkTreeNode 12 85 13 [1,3,12,10,5,11,6,8,0,7,2] [] [] t169035 = true := by
  decide +kernel
def t169034 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169034_ok : checkTreeNode 12 85 13 [1,3,0,10,5,11,6,8,0,7,2] [12] [] t169034 = true := by
  decide +kernel
def t169033 : CertTree := (.advance 4 6 t192566)
theorem t169033_ok : checkTreeNode 12 85 13 [1,3,0,12,5,8,6,10,11,7,2] [] [] t169033 = true := by
  dsimp only [t169033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192566_ok]
  decide +kernel
def t169032 : CertTree := (.conflictDup 0 3 6 8)
theorem t169032_ok : checkTreeNode 12 85 13 [1,3,12,0,5,8,6,10,11,7,2] [] [] t169032 = true := by
  decide +kernel
def t169031 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169031_ok : checkTreeNode 12 85 13 [1,3,0,0,5,8,6,10,11,7,2] [12] [] t169031 = true := by
  decide +kernel
def t169030 : CertTree := (.conflictDup 6 8 8 10)
theorem t169030_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,6,12,11,7,2] [] [] t169030 = true := by
  decide +kernel
def t169029 : CertTree := (.conflictDup 1 3 3 5)
theorem t169029_ok : checkTreeNode 12 85 13 [1,3,12,10,5,8,6,0,11,7,2] [] [] t169029 = true := by
  decide +kernel
def t169028 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169028_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,6,0,11,7,2] [12] [] t169028 = true := by
  decide +kernel
def t169027 : CertTree := (.conflictDup 4 7 8 10)
theorem t169027_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,6,11,12,7,2] [] [] t169027 = true := by
  decide +kernel
def t169026 : CertTree := (.conflictDup 1 4 5 8)
theorem t169026_ok : checkTreeNode 12 85 13 [1,3,12,10,5,8,6,11,0,7,2] [] [] t169026 = true := by
  decide +kernel
def t169025 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169025_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,6,11,0,7,2] [12] [] t169025 = true := by
  decide +kernel
def t169024 : CertTree := (.conflictDup 5 7 8 10)
theorem t169024_ok : checkTreeNode 12 85 13 [1,3,0,8,5,12,6,10,11,7,2] [] [] t169024 = true := by
  decide +kernel
def t169023 : CertTree := (.conflictDup 2 4 8 11)
theorem t169023_ok : checkTreeNode 12 85 13 [1,3,12,8,5,0,6,10,11,7,2] [] [] t169023 = true := by
  decide +kernel
def t169022 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169022_ok : checkTreeNode 12 85 13 [1,3,0,8,5,0,6,10,11,7,2] [12] [] t169022 = true := by
  decide +kernel
def t169021 : CertTree := (.conflictDup 2 4 8 10)
theorem t169021_ok : checkTreeNode 12 85 13 [1,3,11,8,5,0,6,10,12,7,2] [] [] t169021 = true := by
  decide +kernel
def t169020 : CertTree := (.conflictDup 0 5 5 8)
theorem t169020_ok : checkTreeNode 12 85 13 [1,3,11,8,5,12,6,10,0,7,2] [] [] t169020 = true := by
  decide +kernel
def t169019 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t169019_ok : checkTreeNode 12 85 13 [1,3,11,8,5,0,6,10,0,7,2] [12] [] t169019 = true := by
  decide +kernel
def t169018 : CertTree := (.conflictDup 6 8 8 10)
theorem t169018_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,6,12,11,7,2] [] [] t169018 = true := by
  decide +kernel
def t169017 : CertTree := (.conflictDup 2 4 8 11)
theorem t169017_ok : checkTreeNode 12 85 13 [1,3,12,8,5,10,6,0,11,7,2] [] [] t169017 = true := by
  decide +kernel
def t169016 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169016_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,6,0,11,7,2] [12] [] t169016 = true := by
  decide +kernel
def t169015 : CertTree := (.conflictDup 4 7 8 11)
theorem t169015_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,6,11,12,7,2] [] [] t169015 = true := by
  decide +kernel
def t169014 : CertTree := (.conflictDup 0 3 5 7)
theorem t169014_ok : checkTreeNode 12 85 13 [1,3,12,8,5,10,6,11,0,7,2] [] [] t169014 = true := by
  decide +kernel
def t169013 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169013_ok : checkTreeNode 12 85 13 [1,3,0,8,5,10,6,11,0,7,2] [12] [] t169013 = true := by
  decide +kernel
def t169012 : CertTree := (.branch false t192562 [(3,t192563),(5,t192564),(7,t192565)])
theorem t169012_ok : checkTreeNode 12 85 13 [1,3,8,0,5,0,6,0,10,7,2] [] [] t169012 = true := by
  dsimp only [t169012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192562_ok,t192563_ok,t192564_ok,t192565_ok]
  decide +kernel
def t169011 : CertTree := (.branch false t192558 [(3,t192559),(5,t192560),(8,t192561)])
theorem t169011_ok : checkTreeNode 12 85 13 [1,3,8,0,5,0,6,10,0,7,2] [] [] t169011 = true := by
  dsimp only [t169011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192558_ok,t192559_ok,t192560_ok,t192561_ok]
  decide +kernel
def t169010 : CertTree := (.conflictDup 6 8 8 11)
theorem t169010_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,6,12,7,9,2] [] [] t169010 = true := by
  decide +kernel
def t169009 : CertTree := (.conflictDup 0 3 8 10)
theorem t169009_ok : checkTreeNode 12 85 13 [1,3,12,10,5,8,6,0,7,9,2] [] [] t169009 = true := by
  decide +kernel
def t169008 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169008_ok : checkTreeNode 12 85 13 [1,3,0,10,5,8,6,0,7,9,2] [12] [] t169008 = true := by
  decide +kernel
def t169007 : CertTree := (.branch false t192555 [(3,t192556),(9,t192557)])
theorem t169007_ok : checkTreeNode 12 85 13 [1,3,8,0,5,9,6,10,7,0,2] [] [] t169007 = true := by
  dsimp only [t169007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192555_ok,t192556_ok,t192557_ok]
  decide +kernel
def t169006 : CertTree := (.conflictDup 4 6 8 10)
theorem t169006_ok : checkTreeNode 12 85 13 [1,3,11,0,5,12,6,7,9,8,2] [] [] t169006 = true := by
  decide +kernel
def t169005 : CertTree := (.conflictDup 3 5 8 10)
theorem t169005_ok : checkTreeNode 12 85 13 [1,3,11,12,5,0,6,7,9,8,2] [] [] t169005 = true := by
  decide +kernel
def t169004 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t169004_ok : checkTreeNode 12 85 13 [1,3,11,0,5,0,6,7,9,8,2] [12] [] t169004 = true := by
  decide +kernel
def t169003 : CertTree := (.conflictDup 3 6 7 10)
theorem t169003_ok : checkTreeNode 12 85 13 [1,3,0,12,5,9,6,7,11,8,2] [] [] t169003 = true := by
  decide +kernel
def t169002 : CertTree := (.conflictDup 1 3 5 7)
theorem t169002_ok : checkTreeNode 12 85 13 [1,3,12,0,5,9,6,7,11,8,2] [] [] t169002 = true := by
  decide +kernel
def t169001 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169001_ok : checkTreeNode 12 85 13 [1,3,0,0,5,9,6,7,11,8,2] [12] [] t169001 = true := by
  decide +kernel
def t169000 : CertTree := (.conflictDup 5 8 8 11)
theorem t169000_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,6,7,12,8,2] [] [] t169000 = true := by
  decide +kernel
def t168999 : CertTree := (.conflictDup 1 3 5 7)
theorem t168999_ok : checkTreeNode 12 85 13 [1,3,12,11,5,9,6,7,0,8,2] [] [] t168999 = true := by
  decide +kernel
def t168998 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168998_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,6,7,0,8,2] [12] [] t168998 = true := by
  decide +kernel
def t168997 : CertTree := (.conflictDup 3 6 7 10)
theorem t168997_ok : checkTreeNode 12 85 13 [1,3,0,9,5,12,6,7,11,8,2] [] [] t168997 = true := by
  decide +kernel
def t168996 : CertTree := (.conflictDup 2 4 8 11)
theorem t168996_ok : checkTreeNode 12 85 13 [1,3,12,9,5,0,6,7,11,8,2] [] [] t168996 = true := by
  decide +kernel
def t168995 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168995_ok : checkTreeNode 12 85 13 [1,3,0,9,5,0,6,7,11,8,2] [12] [] t168995 = true := by
  decide +kernel
def t168994 : CertTree := (.conflictDup 4 7 8 11)
theorem t168994_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,6,7,12,8,2] [] [] t168994 = true := by
  decide +kernel
def t168993 : CertTree := (.conflictDup 1 4 5 8)
theorem t168993_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,6,7,0,8,2] [] [] t168993 = true := by
  decide +kernel
def t168992 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168992_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,6,7,0,8,2] [12] [] t168992 = true := by
  decide +kernel
def t133611 : CertTree := (.branch false t169057 [(3,t169058),(5,t169059),(9,t169060)])
theorem t133611_ok : checkTreeNode 12 85 12 [1,3,7,0,5,0,9,6,8,0,2] [] [] t133611 = true := by
  dsimp only [t133611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169057_ok,t169058_ok,t169059_ok,t169060_ok]
  decide +kernel
def t133610 : CertTree := (.branch false t169053 [(3,t169054),(5,t169055),(9,t169056)])
theorem t133610_ok : checkTreeNode 12 85 12 [1,3,7,0,5,0,8,6,9,0,2] [] [] t133610 = true := by
  dsimp only [t133610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169053_ok,t169054_ok,t169055_ok,t169056_ok]
  decide +kernel
def t133609 : CertTree := (.branch false t169049 [(3,t169050),(6,t169051),(9,t169052)])
theorem t133609_ok : checkTreeNode 12 85 12 [1,3,7,0,5,8,0,6,9,0,2] [] [] t133609 = true := by
  dsimp only [t133609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169049_ok,t169050_ok,t169051_ok,t169052_ok]
  decide +kernel
def t133608 : CertTree := (.conflictDup 5 7 8 11)
theorem t133608_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,6,10,8,7,2] [] [] t133608 = true := by
  decide +kernel
def t133607 : CertTree := (.conflictDup 3 5 6 8)
theorem t133607_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,6,10,8,7,2] [] [] t133607 = true := by
  decide +kernel
def t133606 : CertTree := (.conflictDup 0 3 8 10)
theorem t133606_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,6,10,8,7,2] [] [] t133606 = true := by
  decide +kernel
def t133605 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133605_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,6,10,8,7,2] [11] [] t133605 = true := by
  decide +kernel
def t133604 : CertTree := (.conflictDup 6 8 8 11)
theorem t133604_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,6,11,8,7,2] [] [] t133604 = true := by
  decide +kernel
def t133603 : CertTree := (.conflictDup 5 7 8 11)
theorem t133603_ok : checkTreeNode 12 85 12 [1,3,10,0,5,11,6,0,8,7,2] [] [] t133603 = true := by
  decide +kernel
def t133602 : CertTree := (.branch false t169046 [(5,t169047),(7,t169048)])
theorem t133602_ok : checkTreeNode 12 85 12 [1,3,10,11,5,0,6,0,8,7,2] [] [] t133602 = true := by
  dsimp only [t133602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169046_ok,t169047_ok,t169048_ok]
  decide +kernel
def t133601 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t133601_ok : checkTreeNode 12 85 12 [1,3,10,0,5,0,6,0,8,7,2] [11] [] t133601 = true := by
  decide +kernel
def t133600 : CertTree := (.conflictDup 5 7 8 10)
theorem t133600_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,6,8,10,7,2] [] [] t133600 = true := by
  decide +kernel
def t133599 : CertTree := (.branch false t169043 [(2,t169044),(5,t169045)])
theorem t133599_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,6,8,10,7,2] [] [] t133599 = true := by
  dsimp only [t133599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169043_ok,t169044_ok,t169045_ok]
  decide +kernel
def t133598 : CertTree := (.conflictDup 1 3 6 8)
theorem t133598_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,6,8,10,7,2] [] [] t133598 = true := by
  decide +kernel
def t133597 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133597_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,6,8,10,7,2] [11] [] t133597 = true := by
  decide +kernel
def t133596 : CertTree := (.branch false t169040 [(2,t169041),(3,t169042)])
theorem t133596_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,6,8,11,7,2] [] [] t133596 = true := by
  dsimp only [t133596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169040_ok,t169041_ok,t169042_ok]
  decide +kernel
def t133595 : CertTree := (.conflictDup 3 5 5 7)
theorem t133595_ok : checkTreeNode 12 85 12 [1,3,0,11,5,10,6,8,0,7,2] [] [] t133595 = true := by
  decide +kernel
def t133594 : CertTree := (.conflictDup 1 3 6 8)
theorem t133594_ok : checkTreeNode 12 85 12 [1,3,11,0,5,10,6,8,0,7,2] [] [] t133594 = true := by
  decide +kernel
def t133593 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133593_ok : checkTreeNode 12 85 12 [1,3,0,0,5,10,6,8,0,7,2] [11] [] t133593 = true := by
  decide +kernel
def t133592 : CertTree := (.branch false t169037 [(2,t169038),(5,t169039)])
theorem t133592_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,6,8,11,7,2] [] [] t133592 = true := by
  dsimp only [t133592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169037_ok,t169038_ok,t169039_ok]
  decide +kernel
def t133591 : CertTree := (.branch false t169034 [(2,t169035),(8,t169036)])
theorem t133591_ok : checkTreeNode 12 85 12 [1,3,0,10,5,11,6,8,0,7,2] [] [] t133591 = true := by
  dsimp only [t133591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169034_ok,t169035_ok,t169036_ok]
  decide +kernel
def t133590 : CertTree := (.conflictDup 1 3 6 8)
theorem t133590_ok : checkTreeNode 12 85 12 [1,3,11,10,5,0,6,8,0,7,2] [] [] t133590 = true := by
  decide +kernel
def t133589 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133589_ok : checkTreeNode 12 85 12 [1,3,0,10,5,0,6,8,0,7,2] [11] [] t133589 = true := by
  decide +kernel
def t133588 : CertTree := (.branch false t169031 [(2,t169032),(3,t169033)])
theorem t133588_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,6,10,11,7,2] [] [] t133588 = true := by
  dsimp only [t133588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169031_ok,t169032_ok,t169033_ok]
  decide +kernel
def t133587 : CertTree := (.conflictDup 3 5 6 8)
theorem t133587_ok : checkTreeNode 12 85 12 [1,3,0,11,5,8,6,10,0,7,2] [] [] t133587 = true := by
  decide +kernel
def t133586 : CertTree := (.conflictDup 1 3 5 7)
theorem t133586_ok : checkTreeNode 12 85 12 [1,3,11,0,5,8,6,10,0,7,2] [] [] t133586 = true := by
  decide +kernel
def t133585 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133585_ok : checkTreeNode 12 85 12 [1,3,0,0,5,8,6,10,0,7,2] [11] [] t133585 = true := by
  decide +kernel
def t133584 : CertTree := (.branch false t169028 [(2,t169029),(7,t169030)])
theorem t133584_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,0,11,7,2] [] [] t133584 = true := by
  dsimp only [t133584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169028_ok,t169029_ok,t169030_ok]
  decide +kernel
def t133583 : CertTree := (.branch false t169025 [(2,t169026),(8,t169027)])
theorem t133583_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,11,0,7,2] [] [] t133583 = true := by
  dsimp only [t133583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169025_ok,t169026_ok,t169027_ok]
  decide +kernel
def t133582 : CertTree := (.conflictDup 1 3 5 7)
theorem t133582_ok : checkTreeNode 12 85 12 [1,3,11,10,5,8,6,0,0,7,2] [] [] t133582 = true := by
  decide +kernel
def t133581 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133581_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,0,0,7,2] [11] [] t133581 = true := by
  decide +kernel
def t133580 : CertTree := (.conflictDup 6 8 8 10)
theorem t133580_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,6,11,10,7,2] [] [] t133580 = true := by
  decide +kernel
def t133579 : CertTree := (.conflictDup 5 7 8 10)
theorem t133579_ok : checkTreeNode 12 85 12 [1,3,0,8,5,11,6,0,10,7,2] [] [] t133579 = true := by
  decide +kernel
def t133578 : CertTree := (.conflictDup 2 4 8 11)
theorem t133578_ok : checkTreeNode 12 85 12 [1,3,11,8,5,0,6,0,10,7,2] [] [] t133578 = true := by
  decide +kernel
def t133577 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133577_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,6,0,10,7,2] [11] [] t133577 = true := by
  decide +kernel
def t133576 : CertTree := (.branch false t169022 [(2,t169023),(5,t169024)])
theorem t133576_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,6,10,11,7,2] [] [] t133576 = true := by
  dsimp only [t133576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169022_ok,t169023_ok,t169024_ok]
  decide +kernel
def t133575 : CertTree := (.conflictDup 4 6 6 8)
theorem t133575_ok : checkTreeNode 12 85 12 [1,3,0,8,5,11,6,10,0,7,2] [] [] t133575 = true := by
  decide +kernel
def t133574 : CertTree := (.branch false t169019 [(5,t169020),(8,t169021)])
theorem t133574_ok : checkTreeNode 12 85 12 [1,3,11,8,5,0,6,10,0,7,2] [] [] t133574 = true := by
  dsimp only [t133574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169019_ok,t169020_ok,t169021_ok]
  decide +kernel
def t133573 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133573_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,6,10,0,7,2] [11] [] t133573 = true := by
  decide +kernel
def t133572 : CertTree := (.branch false t169016 [(2,t169017),(7,t169018)])
theorem t133572_ok : checkTreeNode 12 85 12 [1,3,0,8,5,10,6,0,11,7,2] [] [] t133572 = true := by
  dsimp only [t133572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169016_ok,t169017_ok,t169018_ok]
  decide +kernel
def t133571 : CertTree := (.branch false t169013 [(2,t169014),(8,t169015)])
theorem t133571_ok : checkTreeNode 12 85 12 [1,3,0,8,5,10,6,11,0,7,2] [] [] t133571 = true := by
  dsimp only [t133571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169013_ok,t169014_ok,t169015_ok]
  decide +kernel
def t133570 : CertTree := (.conflictDup 0 3 4 6)
theorem t133570_ok : checkTreeNode 12 85 12 [1,3,11,8,5,10,6,0,0,7,2] [] [] t133570 = true := by
  decide +kernel
def t133569 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133569_ok : checkTreeNode 12 85 12 [1,3,0,8,5,10,6,0,0,7,2] [11] [] t133569 = true := by
  decide +kernel
def t133568 : CertTree := (.advance 0 3 t169012)
theorem t133568_ok : checkTreeNode 12 85 12 [1,3,8,0,5,0,6,0,10,7,2] [] [] t133568 = true := by
  dsimp only [t133568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169012_ok]
  decide +kernel
def t133567 : CertTree := (.advance 0 3 t169011)
theorem t133567_ok : checkTreeNode 12 85 12 [1,3,8,0,5,0,6,10,0,7,2] [] [] t133567 = true := by
  dsimp only [t133567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169011_ok]
  decide +kernel
def t133566 : CertTree := (.conflictDup 6 8 8 11)
theorem t133566_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,6,11,7,8,2] [] [] t133566 = true := by
  decide +kernel
def t133565 : CertTree := (.conflictDup 5 7 8 11)
theorem t133565_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,6,0,7,8,2] [] [] t133565 = true := by
  decide +kernel
def t133564 : CertTree := (.conflictDup 0 3 8 10)
theorem t133564_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,6,0,7,8,2] [] [] t133564 = true := by
  decide +kernel
def t133563 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133563_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,6,0,7,8,2] [11] [] t133563 = true := by
  decide +kernel
def t133562 : CertTree := (.conflictDup 6 8 8 11)
theorem t133562_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,6,11,7,8,2] [] [] t133562 = true := by
  decide +kernel
def t133561 : CertTree := (.conflictDup 5 7 8 11)
theorem t133561_ok : checkTreeNode 12 85 12 [1,3,9,0,5,11,6,0,7,8,2] [] [] t133561 = true := by
  decide +kernel
def t133560 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t133560_ok : checkTreeNode 12 85 12 [1,3,9,11,5,0,6,0,7,8,2] [] [] t133560 = true := by
  decide +kernel
def t133559 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t133559_ok : checkTreeNode 12 85 12 [1,3,9,0,5,0,6,0,7,8,2] [11] [] t133559 = true := by
  decide +kernel
def t133558 : CertTree := (.branch false t169008 [(2,t169009),(7,t169010)])
theorem t133558_ok : checkTreeNode 12 85 12 [1,3,0,10,5,8,6,0,7,9,2] [] [] t133558 = true := by
  dsimp only [t133558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169008_ok,t169009_ok,t169010_ok]
  decide +kernel
def t133557 : CertTree := (.conflictDup 5 7 8 10)
theorem t133557_ok : checkTreeNode 12 85 12 [1,3,0,8,5,11,6,9,7,10,2] [] [] t133557 = true := by
  decide +kernel
def t133556 : CertTree := (.conflictDup 2 4 8 11)
theorem t133556_ok : checkTreeNode 12 85 12 [1,3,11,8,5,0,6,9,7,10,2] [] [] t133556 = true := by
  decide +kernel
def t133555 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133555_ok : checkTreeNode 12 85 12 [1,3,0,8,5,0,6,9,7,10,2] [11] [] t133555 = true := by
  decide +kernel
def t133554 : CertTree := (.conflictDup 6 8 8 10)
theorem t133554_ok : checkTreeNode 12 85 12 [1,3,0,8,5,9,6,11,7,10,2] [] [] t133554 = true := by
  decide +kernel
def t133553 : CertTree := (.conflictDup 2 4 8 11)
theorem t133553_ok : checkTreeNode 12 85 12 [1,3,11,8,5,9,6,0,7,10,2] [] [] t133553 = true := by
  decide +kernel
def t133552 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t133552_ok : checkTreeNode 12 85 12 [1,3,0,8,5,9,6,0,7,10,2] [11] [] t133552 = true := by
  decide +kernel
def t133551 : CertTree := (.advance 0 3 t169007)
theorem t133551_ok : checkTreeNode 12 85 12 [1,3,8,0,5,9,6,10,7,0,2] [] [] t133551 = true := by
  dsimp only [t133551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169007_ok]
  decide +kernel
def t133550 : CertTree := (.conflictDup 5 7 8 10)
theorem t133550_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,6,7,9,8,2] [] [] t133550 = true := by
  decide +kernel
def t133549 : CertTree := (.conflictDup 3 5 7 9)
theorem t133549_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,6,7,9,8,2] [] [] t133549 = true := by
  decide +kernel
def t133548 : CertTree := (.branch false t169004 [(3,t169005),(5,t169006)])
theorem t133548_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,6,7,9,8,2] [] [] t133548 = true := by
  dsimp only [t133548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169004_ok,t169005_ok,t169006_ok]
  decide +kernel
def t133547 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133547_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,6,7,9,8,2] [11] [] t133547 = true := by
  decide +kernel
def t133546 : CertTree := (.branch false t169001 [(2,t169002),(3,t169003)])
theorem t133546_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,6,7,11,8,2] [] [] t133546 = true := by
  dsimp only [t133546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169001_ok,t169002_ok,t169003_ok]
  decide +kernel
def t133545 : CertTree := (.branch false t168998 [(2,t168999),(8,t169000)])
theorem t133545_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,6,7,0,8,2] [] [] t133545 = true := by
  dsimp only [t133545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168998_ok,t168999_ok,t169000_ok]
  decide +kernel
def t133544 : CertTree := (.conflictDup 0 3 5 7)
theorem t133544_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,6,7,0,8,2] [] [] t133544 = true := by
  decide +kernel
def t133543 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t133543_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,6,7,0,8,2] [11] [] t133543 = true := by
  decide +kernel
def t133542 : CertTree := (.branch false t168995 [(2,t168996),(5,t168997)])
theorem t133542_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,6,7,11,8,2] [] [] t133542 = true := by
  dsimp only [t133542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168995_ok,t168996_ok,t168997_ok]
  decide +kernel
def t133541 : CertTree := (.branch false t168992 [(2,t168993),(8,t168994)])
theorem t133541_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,6,7,0,8,2] [] [] t133541 = true := by
  dsimp only [t133541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168992_ok,t168993_ok,t168994_ok]
  decide +kernel
def t133540 : CertTree := (.conflictDup 1 3 3 5)
theorem t133540_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,6,7,0,8,2] [] [] t133540 = true := by
  decide +kernel
def t133539 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133539_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,6,7,0,8,2] [11] [] t133539 = true := by
  decide +kernel
def t95269 : CertTree := (.advance 0 3 t133611)
theorem t95269_ok : checkTreeNode 12 85 11 [1,3,7,0,5,0,9,6,8,0,2] [] [] t95269 = true := by
  dsimp only [t95269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133611_ok]
  decide +kernel
def t95268 : CertTree := (.advance 0 3 t133610)
theorem t95268_ok : checkTreeNode 12 85 11 [1,3,7,0,5,0,8,6,9,0,2] [] [] t95268 = true := by
  dsimp only [t95268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133610_ok]
  decide +kernel
def t95267 : CertTree := (.advance 0 3 t133609)
theorem t95267_ok : checkTreeNode 12 85 11 [1,3,7,0,5,8,0,6,9,0,2] [] [] t95267 = true := by
  dsimp only [t95267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133609_ok]
  decide +kernel
def t95266 : CertTree := (.branch false t133605 [(2,t133606),(3,t133607),(5,t133608)])
theorem t95266_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,10,8,7,2] [] [] t95266 = true := by
  dsimp only [t95266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133605_ok,t133606_ok,t133607_ok,t133608_ok]
  decide +kernel
def t95265 : CertTree := (.conflictDup 4 6 8 10)
theorem t95265_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,6,0,8,7,2] [] [] t95265 = true := by
  decide +kernel
def t95264 : CertTree := (.conflictDup 3 5 8 10)
theorem t95264_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,6,0,8,7,2] [] [] t95264 = true := by
  decide +kernel
def t95263 : CertTree := (.branch false t133601 [(3,t133602),(5,t133603),(7,t133604)])
theorem t95263_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,6,0,8,7,2] [] [] t95263 = true := by
  dsimp only [t95263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133601_ok,t133602_ok,t133603_ok,t133604_ok]
  decide +kernel
def t95262 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t95262_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,0,8,7,2] [10] [] t95262 = true := by
  decide +kernel
def t95261 : CertTree := (.branch false t133597 [(2,t133598),(3,t133599),(5,t133600)])
theorem t95261_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,8,10,7,2] [] [] t95261 = true := by
  dsimp only [t95261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133597_ok,t133598_ok,t133599_ok,t133600_ok]
  decide +kernel
def t95260 : CertTree := (.branch false t133593 [(2,t133594),(3,t133595),(8,t133596)])
theorem t95260_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,6,8,0,7,2] [] [] t95260 = true := by
  dsimp only [t95260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133593_ok,t133594_ok,t133595_ok,t133596_ok]
  decide +kernel
def t95259 : CertTree := (.branch false t133589 [(2,t133590),(5,t133591),(8,t133592)])
theorem t95259_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,6,8,0,7,2] [] [] t95259 = true := by
  dsimp only [t95259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133589_ok,t133590_ok,t133591_ok,t133592_ok]
  decide +kernel
def t95258 : CertTree := (.conflictDup 0 3 6 8)
theorem t95258_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,6,8,0,7,2] [] [] t95258 = true := by
  decide +kernel
def t95257 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95257_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,8,0,7,2] [10] [] t95257 = true := by
  decide +kernel
def t95256 : CertTree := (.conflictDup 4 7 8 11)
theorem t95256_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,0,10,7,2] [] [] t95256 = true := by
  decide +kernel
def t95255 : CertTree := (.branch false t133585 [(2,t133586),(3,t133587),(8,t133588)])
theorem t95255_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,10,0,7,2] [] [] t95255 = true := by
  dsimp only [t95255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133585_ok,t133586_ok,t133587_ok,t133588_ok]
  decide +kernel
def t95254 : CertTree := (.branch false t133581 [(2,t133582),(7,t133583),(8,t133584)])
theorem t95254_ok : checkTreeNode 12 85 11 [1,3,0,10,5,8,6,0,0,7,2] [] [] t95254 = true := by
  dsimp only [t95254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133581_ok,t133582_ok,t133583_ok,t133584_ok]
  decide +kernel
def t95253 : CertTree := (.conflictDup 0 3 5 7)
theorem t95253_ok : checkTreeNode 12 85 11 [1,3,10,0,5,8,6,0,0,7,2] [] [] t95253 = true := by
  decide +kernel
def t95252 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95252_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,0,0,7,2] [10] [] t95252 = true := by
  decide +kernel
def t95251 : CertTree := (.branch false t133577 [(2,t133578),(5,t133579),(7,t133580)])
theorem t95251_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,0,10,7,2] [] [] t95251 = true := by
  dsimp only [t95251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133577_ok,t133578_ok,t133579_ok,t133580_ok]
  decide +kernel
def t95250 : CertTree := (.branch false t133573 [(2,t133574),(5,t133575),(8,t133576)])
theorem t95250_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,10,0,7,2] [] [] t95250 = true := by
  dsimp only [t95250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133573_ok,t133574_ok,t133575_ok,t133576_ok]
  decide +kernel
def t95249 : CertTree := (.branch false t133569 [(2,t133570),(7,t133571),(8,t133572)])
theorem t95249_ok : checkTreeNode 12 85 11 [1,3,0,8,5,10,6,0,0,7,2] [] [] t95249 = true := by
  dsimp only [t95249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133569_ok,t133570_ok,t133571_ok,t133572_ok]
  decide +kernel
def t95248 : CertTree := (.conflictDup 1 3 3 5)
theorem t95248_ok : checkTreeNode 12 85 11 [1,3,10,8,5,0,6,0,0,7,2] [] [] t95248 = true := by
  decide +kernel
def t95247 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95247_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,0,0,7,2] [10] [] t95247 = true := by
  decide +kernel
def t95246 : CertTree := (.advance 1 3 t133568)
theorem t95246_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,0,10,7,2] [] [] t95246 = true := by
  dsimp only [t95246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133568_ok]
  decide +kernel
def t95245 : CertTree := (.advance 1 3 t133567)
theorem t95245_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,10,0,7,2] [] [] t95245 = true := by
  dsimp only [t95245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133567_ok]
  decide +kernel
def t95244 : CertTree := (.dual 1 [(1,p 0x4c84202108)] [])
theorem t95244_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,6,0,0,7,2] [] [] t95244 = true := by
  decide +kernel
def t95243 : CertTree := (.dual 6 [(1,p 0xbaa4a0e4473143188)] [])
theorem t95243_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,6,0,0,7,2] [] [] t95243 = true := by
  decide +kernel
def t95242 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t95242_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,0,0,7,2] [10] [] t95242 = true := by
  decide +kernel
def t95241 : CertTree := (.branch false t133563 [(2,t133564),(5,t133565),(7,t133566)])
theorem t95241_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,6,0,7,8,2] [] [] t95241 = true := by
  dsimp only [t95241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133563_ok,t133564_ok,t133565_ok,t133566_ok]
  decide +kernel
def t95240 : CertTree := (.branch false t133559 [(3,t133560),(5,t133561),(7,t133562)])
theorem t95240_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,6,0,7,8,2] [] [] t95240 = true := by
  dsimp only [t95240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133559_ok,t133560_ok,t133561_ok,t133562_ok]
  decide +kernel
def t95239 : CertTree := (.conflictDup 5 7 8 10)
theorem t95239_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,6,8,7,9,2] [] [] t95239 = true := by
  decide +kernel
def t95238 : CertTree := (.conflictDup 3 5 7 9)
theorem t95238_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,6,8,7,9,2] [] [] t95238 = true := by
  decide +kernel
def t95237 : CertTree := (.conflictDup 0 3 6 8)
theorem t95237_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,6,8,7,9,2] [] [] t95237 = true := by
  decide +kernel
def t95236 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95236_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,8,7,9,2] [10] [] t95236 = true := by
  decide +kernel
def t95235 : CertTree := (.conflictDup 1 3 9 11)
theorem t95235_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,6,8,7,10,2] [] [] t95235 = true := by
  decide +kernel
def t95234 : CertTree := (.conflictDup 4 6 7 9)
theorem t95234_ok : checkTreeNode 12 85 11 [1,3,9,0,5,10,6,8,7,0,2] [] [] t95234 = true := by
  decide +kernel
def t95233 : CertTree := (.conflictDup 3 5 7 9)
theorem t95233_ok : checkTreeNode 12 85 11 [1,3,9,10,5,0,6,8,7,0,2] [] [] t95233 = true := by
  decide +kernel
def t95232 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95232_ok : checkTreeNode 12 85 11 [1,3,9,0,5,0,6,8,7,0,2] [10] [] t95232 = true := by
  decide +kernel
def t95231 : CertTree := (.conflictDup 6 8 8 10)
theorem t95231_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,10,7,9,2] [] [] t95231 = true := by
  decide +kernel
def t95230 : CertTree := (.advance 9 11 t133558)
theorem t95230_ok : checkTreeNode 12 85 11 [1,3,0,10,5,8,6,0,7,9,2] [] [] t95230 = true := by
  dsimp only [t95230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133558_ok]
  decide +kernel
def t95229 : CertTree := (.conflictDup 0 3 5 7)
theorem t95229_ok : checkTreeNode 12 85 11 [1,3,10,0,5,8,6,0,7,9,2] [] [] t95229 = true := by
  decide +kernel
def t95228 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t95228_ok : checkTreeNode 12 85 11 [1,3,0,0,5,8,6,0,7,9,2] [10] [] t95228 = true := by
  decide +kernel
def t95227 : CertTree := (.conflictDup 6 8 8 10)
theorem t95227_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,10,7,9,2] [] [] t95227 = true := by
  decide +kernel
def t95226 : CertTree := (.conflictDup 5 7 8 10)
theorem t95226_ok : checkTreeNode 12 85 11 [1,3,0,8,5,10,6,0,7,9,2] [] [] t95226 = true := by
  decide +kernel
def t95225 : CertTree := (.conflictDup 2 4 8 11)
theorem t95225_ok : checkTreeNode 12 85 11 [1,3,10,8,5,0,6,0,7,9,2] [] [] t95225 = true := by
  decide +kernel
def t95224 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t95224_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,0,7,9,2] [10] [] t95224 = true := by
  decide +kernel
def t95223 : CertTree := (.branch false t133555 [(2,t133556),(5,t133557)])
theorem t95223_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,9,7,10,2] [] [] t95223 = true := by
  dsimp only [t95223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133555_ok,t133556_ok,t133557_ok]
  decide +kernel
def t95222 : CertTree := (.conflictDup 5 7 7 9)
theorem t95222_ok : checkTreeNode 12 85 11 [1,3,0,8,5,10,6,9,7,0,2] [] [] t95222 = true := by
  decide +kernel
def t95221 : CertTree := (.conflictDup 0 4 6 9)
theorem t95221_ok : checkTreeNode 12 85 11 [1,3,10,8,5,0,6,9,7,0,2] [] [] t95221 = true := by
  decide +kernel
def t95220 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t95220_ok : checkTreeNode 12 85 11 [1,3,0,8,5,0,6,9,7,0,2] [10] [] t95220 = true := by
  decide +kernel
def t95219 : CertTree := (.branch false t133552 [(2,t133553),(7,t133554)])
theorem t95219_ok : checkTreeNode 12 85 11 [1,3,0,8,5,9,6,0,7,10,2] [] [] t95219 = true := by
  dsimp only [t95219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133552_ok,t133553_ok,t133554_ok]
  decide +kernel
def t95218 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t95218_ok : checkTreeNode 12 85 11 [1,3,0,8,5,9,6,10,7,0,2] [] [] t95218 = true := by
  decide +kernel
def t95217 : CertTree := (.conflictDup 0 3 4 6)
theorem t95217_ok : checkTreeNode 12 85 11 [1,3,10,8,5,9,6,0,7,0,2] [] [] t95217 = true := by
  decide +kernel
def t95216 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95216_ok : checkTreeNode 12 85 11 [1,3,0,8,5,9,6,0,7,0,2] [10] [] t95216 = true := by
  decide +kernel
def t95215 : CertTree := (.conflictDup 0 3 9 11)
theorem t95215_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,9,7,10,2] [] [] t95215 = true := by
  decide +kernel
def t95214 : CertTree := (.conflictDup 5 7 7 9)
theorem t95214_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,6,9,7,0,2] [] [] t95214 = true := by
  decide +kernel
def t95213 : CertTree := (.conflictDup 0 4 6 9)
theorem t95213_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,6,9,7,0,2] [] [] t95213 = true := by
  decide +kernel
def t95212 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95212_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,9,7,0,2] [10] [] t95212 = true := by
  decide +kernel
def t95211 : CertTree := (.conflictDup 0 3 9 11)
theorem t95211_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,6,0,7,10,2] [] [] t95211 = true := by
  decide +kernel
def t95210 : CertTree := (.advance 1 3 t133551)
theorem t95210_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,6,10,7,0,2] [] [] t95210 = true := by
  dsimp only [t95210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133551_ok]
  decide +kernel
def t95209 : CertTree := (.conflictDup 3 5 5 7)
theorem t95209_ok : checkTreeNode 12 85 11 [1,3,8,10,5,9,6,0,7,0,2] [] [] t95209 = true := by
  decide +kernel
def t95208 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t95208_ok : checkTreeNode 12 85 11 [1,3,8,0,5,9,6,0,7,0,2] [10] [] t95208 = true := by
  decide +kernel
def t95207 : CertTree := (.branch false t133547 [(2,t133548),(3,t133549),(5,t133550)])
theorem t95207_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,7,9,8,2] [] [] t95207 = true := by
  dsimp only [t95207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133547_ok,t133548_ok,t133549_ok,t133550_ok]
  decide +kernel
def t95206 : CertTree := (.branch false t133543 [(2,t133544),(3,t133545),(8,t133546)])
theorem t95206_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,6,7,0,8,2] [] [] t95206 = true := by
  dsimp only [t95206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133543_ok,t133544_ok,t133545_ok,t133546_ok]
  decide +kernel
def t95205 : CertTree := (.branch false t133539 [(2,t133540),(5,t133541),(8,t133542)])
theorem t95205_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,6,7,0,8,2] [] [] t95205 = true := by
  dsimp only [t95205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133539_ok,t133540_ok,t133541_ok,t133542_ok]
  decide +kernel
def t95204 : CertTree := (.conflictDup 4 6 7 9)
theorem t95204_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,6,7,8,9,2] [] [] t95204 = true := by
  decide +kernel
def t95203 : CertTree := (.conflictDup 3 5 7 9)
theorem t95203_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,6,7,8,9,2] [] [] t95203 = true := by
  decide +kernel
def t95202 : CertTree := (.conflictDup 1 3 6 8)
theorem t95202_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,6,7,8,9,2] [] [] t95202 = true := by
  decide +kernel
def t95201 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t95201_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,6,7,8,9,2] [10] [] t95201 = true := by
  decide +kernel
def t95200 : CertTree := (.conflictDup 0 3 9 11)
theorem t95200_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,7,9,10,2] [] [] t95200 = true := by
  decide +kernel
def t95199 : CertTree := (.conflictDup 5 7 7 9)
theorem t95199_ok : checkTreeNode 12 85 11 [1,3,8,0,5,10,6,7,9,0,2] [] [] t95199 = true := by
  decide +kernel
def t95198 : CertTree := (.conflictDup 0 4 6 9)
theorem t95198_ok : checkTreeNode 12 85 11 [1,3,8,10,5,0,6,7,9,0,2] [] [] t95198 = true := by
  decide +kernel
def t95197 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t95197_ok : checkTreeNode 12 85 11 [1,3,8,0,5,0,6,7,9,0,2] [10] [] t95197 = true := by
  decide +kernel
def t58137 : CertTree := (.conflictDup 0 3 9 11)
theorem t58137_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,0,6,8,9,2] [] [] t58137 = true := by
  decide +kernel
def t58136 : CertTree := (.advance 1 3 t95269)
theorem t58136_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,9,6,8,0,2] [] [] t58136 = true := by
  dsimp only [t58136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95269_ok]
  decide +kernel
def t58135 : CertTree := (.conflictDup 4 6 7 9)
theorem t58135_ok : checkTreeNode 12 85 10 [1,3,7,0,5,9,0,6,8,0,2] [] [] t58135 = true := by
  decide +kernel
def t58134 : CertTree := (.conflictDup 3 5 7 9)
theorem t58134_ok : checkTreeNode 12 85 10 [1,3,7,9,5,0,0,6,8,0,2] [] [] t58134 = true := by
  decide +kernel
def t58133 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t58133_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,0,6,8,0,2] [9] [] t58133 = true := by
  decide +kernel
def t58132 : CertTree := (.conflictDup 0 3 9 11)
theorem t58132_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,8,6,0,9,2] [] [] t58132 = true := by
  decide +kernel
def t58131 : CertTree := (.advance 1 3 t95268)
theorem t58131_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,8,6,9,0,2] [] [] t58131 = true := by
  dsimp only [t58131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95268_ok]
  decide +kernel
def t58130 : CertTree := (.conflictDup 4 6 6 8)
theorem t58130_ok : checkTreeNode 12 85 10 [1,3,7,0,5,9,8,6,0,0,2] [] [] t58130 = true := by
  decide +kernel
def t58129 : CertTree := (.conflictDup 3 5 6 8)
theorem t58129_ok : checkTreeNode 12 85 10 [1,3,7,9,5,0,8,6,0,0,2] [] [] t58129 = true := by
  decide +kernel
def t58128 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t58128_ok : checkTreeNode 12 85 10 [1,3,7,0,5,0,8,6,0,0,2] [9] [] t58128 = true := by
  decide +kernel
def t58127 : CertTree := (.conflictDup 0 3 9 11)
theorem t58127_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,0,6,0,9,2] [] [] t58127 = true := by
  decide +kernel
def t58126 : CertTree := (.advance 1 3 t95267)
theorem t58126_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,0,6,9,0,2] [] [] t58126 = true := by
  dsimp only [t58126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95267_ok]
  decide +kernel
def t58125 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t58125_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,9,6,0,0,2] [] [] t58125 = true := by
  decide +kernel
def t58124 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t58124_ok : checkTreeNode 12 85 10 [1,3,7,9,5,8,0,6,0,0,2] [] [] t58124 = true := by
  decide +kernel
def t58123 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t58123_ok : checkTreeNode 12 85 10 [1,3,7,0,5,8,0,6,0,0,2] [9] [] t58123 = true := by
  decide +kernel
def t58122 : CertTree := (.branch false t95262 [(2,t95263),(3,t95264),(5,t95265),(7,t95266)])
theorem t58122_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,0,8,7,2] [] [] t58122 = true := by
  dsimp only [t58122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95262_ok,t95263_ok,t95264_ok,t95265_ok,t95266_ok]
  decide +kernel
def t58121 : CertTree := (.branch false t95257 [(2,t95258),(3,t95259),(5,t95260),(8,t95261)])
theorem t58121_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,8,0,7,2] [] [] t58121 = true := by
  dsimp only [t58121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95257_ok,t95258_ok,t95259_ok,t95260_ok,t95261_ok]
  decide +kernel
def t58120 : CertTree := (.branch false t95252 [(2,t95253),(3,t95254),(7,t95255),(8,t95256)])
theorem t58120_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,6,0,0,7,2] [] [] t58120 = true := by
  dsimp only [t58120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95252_ok,t95253_ok,t95254_ok,t95255_ok,t95256_ok]
  decide +kernel
def t58119 : CertTree := (.branch false t95247 [(2,t95248),(5,t95249),(7,t95250),(8,t95251)])
theorem t58119_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,6,0,0,7,2] [] [] t58119 = true := by
  dsimp only [t58119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95247_ok,t95248_ok,t95249_ok,t95250_ok,t95251_ok]
  decide +kernel
def t58118 : CertTree := (.branch false t95242 [(3,t95243),(5,t95244),(7,t95245),(8,t95246)])
theorem t58118_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,0,0,7,2] [] [] t58118 = true := by
  dsimp only [t58118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95242_ok,t95243_ok,t95244_ok,t95245_ok,t95246_ok]
  decide +kernel
def t58117 : CertTree := (.conflictDup 6 8 8 10)
theorem t58117_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,9,7,8,2] [] [] t58117 = true := by
  decide +kernel
def t58116 : CertTree := (.conflictDup 5 7 8 10)
theorem t58116_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,6,0,7,8,2] [] [] t58116 = true := by
  decide +kernel
def t58115 : CertTree := (.advance 9 11 t95241)
theorem t58115_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,6,0,7,8,2] [] [] t58115 = true := by
  dsimp only [t58115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95241_ok]
  decide +kernel
def t58114 : CertTree := (.advance 9 11 t95240)
theorem t58114_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,6,0,7,8,2] [] [] t58114 = true := by
  dsimp only [t58114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95240_ok]
  decide +kernel
def t58113 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t58113_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,0,7,8,2] [9] [] t58113 = true := by
  decide +kernel
def t58112 : CertTree := (.branch false t95236 [(2,t95237),(3,t95238),(5,t95239)])
theorem t58112_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,8,7,9,2] [] [] t58112 = true := by
  dsimp only [t58112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95236_ok,t95237_ok,t95238_ok,t95239_ok]
  decide +kernel
def t58111 : CertTree := (.conflictDup 5 7 7 9)
theorem t58111_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,6,8,7,0,2] [] [] t58111 = true := by
  decide +kernel
def t58110 : CertTree := (.conflictDup 3 5 6 8)
theorem t58110_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,6,8,7,0,2] [] [] t58110 = true := by
  decide +kernel
def t58109 : CertTree := (.branch false t95232 [(3,t95233),(5,t95234),(9,t95235)])
theorem t58109_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,6,8,7,0,2] [] [] t58109 = true := by
  dsimp only [t58109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95232_ok,t95233_ok,t95234_ok,t95235_ok]
  decide +kernel
def t58108 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58108_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,8,7,0,2] [9] [] t58108 = true := by
  decide +kernel
def t58107 : CertTree := (.branch false t95228 [(2,t95229),(3,t95230),(7,t95231)])
theorem t58107_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,6,0,7,9,2] [] [] t58107 = true := by
  dsimp only [t58107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95228_ok,t95229_ok,t95230_ok,t95231_ok]
  decide +kernel
def t58106 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a38f2c518828c2),(834,p 0xb96a48b1c318818c2)] [])
theorem t58106_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,6,9,7,0,2] [] [] t58106 = true := by
  decide +kernel
def t58105 : CertTree := (.conflictDup 3 5 5 7)
theorem t58105_ok : checkTreeNode 12 85 10 [1,3,0,9,5,8,6,0,7,0,2] [] [] t58105 = true := by
  decide +kernel
def t58104 : CertTree := (.conflictDup 0 3 4 6)
theorem t58104_ok : checkTreeNode 12 85 10 [1,3,9,0,5,8,6,0,7,0,2] [] [] t58104 = true := by
  decide +kernel
def t58103 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t58103_ok : checkTreeNode 12 85 10 [1,3,0,0,5,8,6,0,7,0,2] [9] [] t58103 = true := by
  decide +kernel
def t58102 : CertTree := (.branch false t95224 [(2,t95225),(5,t95226),(7,t95227)])
theorem t58102_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,6,0,7,9,2] [] [] t58102 = true := by
  dsimp only [t58102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95224_ok,t95225_ok,t95226_ok,t95227_ok]
  decide +kernel
def t58101 : CertTree := (.branch false t95220 [(2,t95221),(5,t95222),(9,t95223)])
theorem t58101_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,6,9,7,0,2] [] [] t58101 = true := by
  dsimp only [t58101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95220_ok,t95221_ok,t95222_ok,t95223_ok]
  decide +kernel
def t58100 : CertTree := (.branch false t95216 [(2,t95217),(7,t95218),(9,t95219)])
theorem t58100_ok : checkTreeNode 12 85 10 [1,3,0,8,5,9,6,0,7,0,2] [] [] t58100 = true := by
  dsimp only [t58100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95216_ok,t95217_ok,t95218_ok,t95219_ok]
  decide +kernel
def t58099 : CertTree := (.conflictDup 0 3 3 5)
theorem t58099_ok : checkTreeNode 12 85 10 [1,3,9,8,5,0,6,0,7,0,2] [] [] t58099 = true := by
  decide +kernel
def t58098 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58098_ok : checkTreeNode 12 85 10 [1,3,0,8,5,0,6,0,7,0,2] [9] [] t58098 = true := by
  decide +kernel
def t58097 : CertTree := (.conflictDup 1 3 9 11)
theorem t58097_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,0,7,9,2] [] [] t58097 = true := by
  decide +kernel
def t58096 : CertTree := (.branch false t95212 [(3,t95213),(5,t95214),(9,t95215)])
theorem t58096_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,9,7,0,2] [] [] t58096 = true := by
  dsimp only [t58096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95212_ok,t95213_ok,t95214_ok,t95215_ok]
  decide +kernel
def t58095 : CertTree := (.branch false t95208 [(3,t95209),(7,t95210),(9,t95211)])
theorem t58095_ok : checkTreeNode 12 85 10 [1,3,8,0,5,9,6,0,7,0,2] [] [] t58095 = true := by
  dsimp only [t58095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95208_ok,t95209_ok,t95210_ok,t95211_ok]
  decide +kernel
def t58094 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t58094_ok : checkTreeNode 12 85 10 [1,3,8,9,5,0,6,0,7,0,2] [] [] t58094 = true := by
  decide +kernel
def t58093 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t58093_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,0,7,0,2] [9] [] t58093 = true := by
  decide +kernel
def t58092 : CertTree := (.advance 9 11 t95207)
theorem t58092_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,7,9,8,2] [] [] t58092 = true := by
  dsimp only [t58092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95207_ok]
  decide +kernel
def t58091 : CertTree := (.advance 9 11 t95206)
theorem t58091_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,6,7,0,8,2] [] [] t58091 = true := by
  dsimp only [t58091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95206_ok]
  decide +kernel
def t58090 : CertTree := (.advance 9 11 t95205)
theorem t58090_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,6,7,0,8,2] [] [] t58090 = true := by
  dsimp only [t58090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95205_ok]
  decide +kernel
def t58089 : CertTree := (.conflictDup 0 3 6 8)
theorem t58089_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,6,7,0,8,2] [] [] t58089 = true := by
  decide +kernel
def t58088 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t58088_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,7,0,8,2] [9] [] t58088 = true := by
  decide +kernel
def t58087 : CertTree := (.branch false t95201 [(2,t95202),(3,t95203),(5,t95204)])
theorem t58087_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,7,8,9,2] [] [] t58087 = true := by
  dsimp only [t58087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95201_ok,t95202_ok,t95203_ok,t95204_ok]
  decide +kernel
def t58086 : CertTree := (.conflictDup 5 7 7 9)
theorem t58086_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,6,7,8,0,2] [] [] t58086 = true := by
  decide +kernel
def t58085 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t58085_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,6,7,8,0,2] [] [] t58085 = true := by
  decide +kernel
def t58084 : CertTree := (.conflictDup 0 3 6 8)
theorem t58084_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,6,7,8,0,2] [] [] t58084 = true := by
  decide +kernel
def t58083 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t58083_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,6,7,8,0,2] [9] [] t58083 = true := by
  decide +kernel
def t58082 : CertTree := (.conflictDup 1 3 9 11)
theorem t58082_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,7,0,9,2] [] [] t58082 = true := by
  decide +kernel
def t58081 : CertTree := (.branch false t95197 [(3,t95198),(5,t95199),(9,t95200)])
theorem t58081_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,7,9,0,2] [] [] t58081 = true := by
  dsimp only [t58081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95197_ok,t95198_ok,t95199_ok,t95200_ok]
  decide +kernel
def t58080 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t58080_ok : checkTreeNode 12 85 10 [1,3,8,0,5,9,6,7,0,0,2] [] [] t58080 = true := by
  decide +kernel
def t58079 : CertTree := (.dual 10000 [(1250,p 0x175cb4a0524e4483143188),(1250,p 0xa528318c)] [])
theorem t58079_ok : checkTreeNode 12 85 10 [1,3,8,9,5,0,6,7,0,0,2] [] [] t58079 = true := by
  decide +kernel
def t58078 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t58078_ok : checkTreeNode 12 85 10 [1,3,8,0,5,0,6,7,0,0,2] [9] [] t58078 = true := by
  decide +kernel
def t30921 : CertTree := (.conflictDup 1 3 9 11)
theorem t30921_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,0,6,0,8,2] [] [] t30921 = true := by
  decide +kernel
def t30920 : CertTree := (.branch false t58133 [(3,t58134),(5,t58135),(6,t58136),(9,t58137)])
theorem t30920_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,0,6,8,0,2] [] [] t30920 = true := by
  dsimp only [t30920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58133_ok,t58134_ok,t58135_ok,t58136_ok,t58137_ok]
  decide +kernel
def t30919 : CertTree := (.branch false t58128 [(3,t58129),(5,t58130),(8,t58131),(9,t58132)])
theorem t30919_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,8,6,0,0,2] [] [] t30919 = true := by
  dsimp only [t30919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58128_ok,t58129_ok,t58130_ok,t58131_ok,t58132_ok]
  decide +kernel
def t30918 : CertTree := (.branch false t58123 [(3,t58124),(6,t58125),(8,t58126),(9,t58127)])
theorem t30918_ok : checkTreeNode 12 85 9 [1,3,7,0,5,8,0,6,0,0,2] [] [] t30918 = true := by
  dsimp only [t30918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58123_ok,t58124_ok,t58125_ok,t58126_ok,t58127_ok]
  decide +kernel
def t30917 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t30917_ok : checkTreeNode 12 85 9 [1,3,7,8,5,0,0,6,0,0,2] [] [] t30917 = true := by
  decide +kernel
def t30916 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t30916_ok : checkTreeNode 12 85 9 [1,3,7,0,5,0,0,6,0,0,2] [8] [] t30916 = true := by
  decide +kernel
def t30915 : CertTree := (.advance 9 11 t58122)
theorem t30915_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,0,8,7,2] [] [] t30915 = true := by
  dsimp only [t30915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58122_ok]
  decide +kernel
def t30914 : CertTree := (.advance 9 11 t58121)
theorem t30914_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,8,0,7,2] [] [] t30914 = true := by
  dsimp only [t30914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58121_ok]
  decide +kernel
def t30913 : CertTree := (.advance 9 11 t58120)
theorem t30913_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,6,0,0,7,2] [] [] t30913 = true := by
  dsimp only [t30913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58120_ok]
  decide +kernel
def t30912 : CertTree := (.advance 9 11 t58119)
theorem t30912_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,6,0,0,7,2] [] [] t30912 = true := by
  dsimp only [t30912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58119_ok]
  decide +kernel
def t30911 : CertTree := (.advance 9 11 t58118)
theorem t30911_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,6,0,0,7,2] [] [] t30911 = true := by
  dsimp only [t30911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58118_ok]
  decide +kernel
def t30910 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t30910_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,0,0,7,2] [8] [] t30910 = true := by
  decide +kernel
def t30909 : CertTree := (.branch false t58113 [(2,t58114),(3,t58115),(5,t58116),(7,t58117)])
theorem t30909_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,0,7,8,2] [] [] t30909 = true := by
  dsimp only [t30909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58113_ok,t58114_ok,t58115_ok,t58116_ok,t58117_ok]
  decide +kernel
def t30908 : CertTree := (.branch false t58108 [(2,t58109),(3,t58110),(5,t58111),(9,t58112)])
theorem t30908_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,8,7,0,2] [] [] t30908 = true := by
  dsimp only [t30908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58108_ok,t58109_ok,t58110_ok,t58111_ok,t58112_ok]
  decide +kernel
def t30907 : CertTree := (.branch false t58103 [(2,t58104),(3,t58105),(7,t58106),(9,t58107)])
theorem t30907_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,6,0,7,0,2] [] [] t30907 = true := by
  dsimp only [t30907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58103_ok,t58104_ok,t58105_ok,t58106_ok,t58107_ok]
  decide +kernel
def t30906 : CertTree := (.branch false t58098 [(2,t58099),(5,t58100),(7,t58101),(9,t58102)])
theorem t30906_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,6,0,7,0,2] [] [] t30906 = true := by
  dsimp only [t30906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58098_ok,t58099_ok,t58100_ok,t58101_ok,t58102_ok]
  decide +kernel
def t30905 : CertTree := (.branch false t58093 [(3,t58094),(5,t58095),(7,t58096),(9,t58097)])
theorem t30905_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,6,0,7,0,2] [] [] t30905 = true := by
  dsimp only [t30905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58093_ok,t58094_ok,t58095_ok,t58096_ok,t58097_ok]
  decide +kernel
def t30904 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t30904_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,0,7,0,2] [8] [] t30904 = true := by
  decide +kernel
def t30903 : CertTree := (.branch false t58088 [(2,t58089),(3,t58090),(5,t58091),(8,t58092)])
theorem t30903_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,7,0,8,2] [] [] t30903 = true := by
  dsimp only [t30903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58088_ok,t58089_ok,t58090_ok,t58091_ok,t58092_ok]
  decide +kernel
def t30902 : CertTree := (.branch false t58083 [(2,t58084),(3,t58085),(5,t58086),(9,t58087)])
theorem t30902_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,7,8,0,2] [] [] t30902 = true := by
  dsimp only [t30902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58083_ok,t58084_ok,t58085_ok,t58086_ok,t58087_ok]
  decide +kernel
def t30901 : CertTree := (.conflictDup 4 6 6 8)
theorem t30901_ok : checkTreeNode 12 85 9 [1,3,0,0,5,8,6,7,0,0,2] [] [] t30901 = true := by
  decide +kernel
def t30900 : CertTree := (.conflictDup 3 5 6 8)
theorem t30900_ok : checkTreeNode 12 85 9 [1,3,0,8,5,0,6,7,0,0,2] [] [] t30900 = true := by
  decide +kernel
def t30899 : CertTree := (.branch false t58078 [(3,t58079),(5,t58080),(8,t58081),(9,t58082)])
theorem t30899_ok : checkTreeNode 12 85 9 [1,3,8,0,5,0,6,7,0,0,2] [] [] t30899 = true := by
  dsimp only [t30899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58078_ok,t58079_ok,t58080_ok,t58081_ok,t58082_ok]
  decide +kernel
def t30898 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t30898_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,6,7,0,0,2] [8] [] t30898 = true := by
  decide +kernel
def t15506 : CertTree := (.branch false t30916 [(3,t30917),(5,t30918),(6,t30919),(8,t30920),(9,t30921)])
theorem t15506_ok : checkTreeNode 12 85 8 [1,3,7,0,5,0,0,6,0,0,2] [] [] t15506 = true := by
  dsimp only [t15506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30916_ok,t30917_ok,t30918_ok,t30919_ok,t30920_ok,t30921_ok]
  decide +kernel
def t15505 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t15505_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,6,0,0,2] [7] [] t15505 = true := by
  decide +kernel
def t15504 : CertTree := (.branch false t30910 [(2,t30911),(3,t30912),(5,t30913),(7,t30914),(8,t30915)])
theorem t15504_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,0,0,7,2] [] [] t15504 = true := by
  dsimp only [t15504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30910_ok,t30911_ok,t30912_ok,t30913_ok,t30914_ok,t30915_ok]
  decide +kernel
def t15503 : CertTree := (.branch false t30904 [(2,t30905),(3,t30906),(5,t30907),(7,t30908),(9,t30909)])
theorem t15503_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,0,7,0,2] [] [] t15503 = true := by
  dsimp only [t15503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30904_ok,t30905_ok,t30906_ok,t30907_ok,t30908_ok,t30909_ok]
  decide +kernel
def t15502 : CertTree := (.branch false t30898 [(2,t30899),(3,t30900),(5,t30901),(8,t30902),(9,t30903)])
theorem t15502_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,6,7,0,0,2] [] [] t15502 = true := by
  dsimp only [t15502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30898_ok,t30899_ok,t30900_ok,t30901_ok,t30902_ok,t30903_ok]
  decide +kernel
end Pure12L85
