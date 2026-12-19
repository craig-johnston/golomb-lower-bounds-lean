import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209512 : CertTree := (.conflictDup 0 4 8 11)
theorem t209512_ok : checkTreeNode 12 85 16 [1,5,14,4,12,10,3,8,15,7,2] [] [] t209512 = true := by
  decide +kernel
def t209511 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t209511_ok : checkTreeNode 12 85 16 [1,5,14,4,12,10,3,8,0,7,2] [15] [] t209511 = true := by
  decide +kernel
def t209510 : CertTree := (.conflictDup 1 3 8 11)
theorem t209510_ok : checkTreeNode 12 85 16 [1,5,15,4,8,14,3,10,11,7,2] [] [] t209510 = true := by
  decide +kernel
def t209509 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209509_ok : checkTreeNode 12 85 16 [1,5,0,4,8,14,3,10,11,7,2] [15] [] t209509 = true := by
  decide +kernel
def t209508 : CertTree := (.conflictDup 5 8 8 11)
theorem t209508_ok : checkTreeNode 12 85 16 [1,5,0,4,8,11,3,10,15,7,2] [] [] t209508 = true := by
  decide +kernel
def t209507 : CertTree := (.conflictDup 1 4 5 8)
theorem t209507_ok : checkTreeNode 12 85 16 [1,5,15,4,8,11,3,10,0,7,2] [] [] t209507 = true := by
  decide +kernel
def t209506 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209506_ok : checkTreeNode 12 85 16 [1,5,0,4,8,11,3,10,0,7,2] [15] [] t209506 = true := by
  decide +kernel
def t209505 : CertTree := (.conflictDup 5 8 8 11)
theorem t209505_ok : checkTreeNode 12 85 16 [1,5,0,4,8,10,3,11,15,7,2] [] [] t209505 = true := by
  decide +kernel
def t209504 : CertTree := (.conflictDup 1 4 5 8)
theorem t209504_ok : checkTreeNode 12 85 16 [1,5,15,4,8,10,3,11,0,7,2] [] [] t209504 = true := by
  decide +kernel
def t209503 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t209503_ok : checkTreeNode 12 85 16 [1,5,0,4,8,10,3,11,0,7,2] [15] [] t209503 = true := by
  decide +kernel
def t205718 : CertTree := (.conflictDup 5 8 8 10)
theorem t205718_ok : checkTreeNode 12 85 15 [1,5,0,4,12,10,3,8,14,7,2] [] [] t205718 = true := by
  decide +kernel
def t205717 : CertTree := (.branch false t209511 [(8,t209512)])
theorem t205717_ok : checkTreeNode 12 85 15 [1,5,14,4,12,10,3,8,0,7,2] [] [] t205717 = true := by
  dsimp only [t205717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209511_ok,t209512_ok]
  decide +kernel
def t205716 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205716_ok : checkTreeNode 12 85 15 [1,5,0,4,12,10,3,8,0,7,2] [14] [] t205716 = true := by
  decide +kernel
def t205715 : CertTree := (.conflictDup 4 7 8 11)
theorem t205715_ok : checkTreeNode 12 85 15 [1,5,0,4,12,8,3,10,14,7,2] [] [] t205715 = true := by
  decide +kernel
def t205714 : CertTree := (.conflictDup 1 4 4 7)
theorem t205714_ok : checkTreeNode 12 85 15 [1,5,14,4,12,8,3,10,0,7,2] [] [] t205714 = true := by
  decide +kernel
def t205713 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t205713_ok : checkTreeNode 12 85 15 [1,5,0,4,12,8,3,10,0,7,2] [14] [] t205713 = true := by
  decide +kernel
def t205712 : CertTree := (.branch false t209509 [(2,t209510)])
theorem t205712_ok : checkTreeNode 12 85 15 [1,5,0,4,8,14,3,10,11,7,2] [] [] t205712 = true := by
  dsimp only [t205712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209509_ok,t209510_ok]
  decide +kernel
def t205711 : CertTree := (.conflictDup 0 3 8 11)
theorem t205711_ok : checkTreeNode 12 85 15 [1,5,14,4,8,0,3,10,11,7,2] [] [] t205711 = true := by
  decide +kernel
def t205710 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205710_ok : checkTreeNode 12 85 15 [1,5,0,4,8,0,3,10,11,7,2] [14] [] t205710 = true := by
  decide +kernel
def t205709 : CertTree := (.branch false t209506 [(2,t209507),(8,t209508)])
theorem t205709_ok : checkTreeNode 12 85 15 [1,5,0,4,8,11,3,10,0,7,2] [] [] t205709 = true := by
  dsimp only [t205709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209506_ok,t209507_ok,t209508_ok]
  decide +kernel
def t205708 : CertTree := (.branch false t209503 [(2,t209504),(8,t209505)])
theorem t205708_ok : checkTreeNode 12 85 15 [1,5,0,4,8,10,3,11,0,7,2] [] [] t205708 = true := by
  dsimp only [t205708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209503_ok,t209504_ok,t209505_ok]
  decide +kernel
def t195716 : CertTree := (.branch false t205716 [(2,t205717),(8,t205718)])
theorem t195716_ok : checkTreeNode 12 85 14 [1,5,0,4,12,10,3,8,0,7,2] [] [] t195716 = true := by
  dsimp only [t195716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205716_ok,t205717_ok,t205718_ok]
  decide +kernel
def t195715 : CertTree := (.conflictDup 3 6 7 10)
theorem t195715_ok : checkTreeNode 12 85 14 [1,5,0,4,10,13,3,8,12,7,2] [] [] t195715 = true := by
  decide +kernel
def t195714 : CertTree := (.conflictDup 0 3 8 10)
theorem t195714_ok : checkTreeNode 12 85 14 [1,5,13,4,10,0,3,8,12,7,2] [] [] t195714 = true := by
  decide +kernel
def t195713 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195713_ok : checkTreeNode 12 85 14 [1,5,0,4,10,0,3,8,12,7,2] [13] [] t195713 = true := by
  decide +kernel
def t195712 : CertTree := (.conflictDup 4 6 8 11)
theorem t195712_ok : checkTreeNode 12 85 14 [1,5,0,4,10,12,3,8,13,7,2] [] [] t195712 = true := by
  decide +kernel
def t195711 : CertTree := (.conflictDup 0 4 5 8)
theorem t195711_ok : checkTreeNode 12 85 14 [1,5,13,4,10,12,3,8,0,7,2] [] [] t195711 = true := by
  decide +kernel
def t195710 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195710_ok : checkTreeNode 12 85 14 [1,5,0,4,10,12,3,8,0,7,2] [13] [] t195710 = true := by
  decide +kernel
def t195709 : CertTree := (.conflictDup 0 4 8 11)
theorem t195709_ok : checkTreeNode 12 85 14 [1,5,12,4,10,0,3,8,13,7,2] [] [] t195709 = true := by
  decide +kernel
def t195708 : CertTree := (.conflictDup 2 4 5 7)
theorem t195708_ok : checkTreeNode 12 85 14 [1,5,12,4,10,13,3,8,0,7,2] [] [] t195708 = true := by
  decide +kernel
def t195707 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t195707_ok : checkTreeNode 12 85 14 [1,5,12,4,10,0,3,8,0,7,2] [13] [] t195707 = true := by
  decide +kernel
def t195706 : CertTree := (.conflictDup 3 5 8 10)
theorem t195706_ok : checkTreeNode 12 85 14 [1,5,0,4,13,8,3,12,10,7,2] [] [] t195706 = true := by
  decide +kernel
def t195705 : CertTree := (.conflictDup 0 3 8 11)
theorem t195705_ok : checkTreeNode 12 85 14 [1,5,13,4,0,8,3,12,10,7,2] [] [] t195705 = true := by
  decide +kernel
def t195704 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195704_ok : checkTreeNode 12 85 14 [1,5,0,4,0,8,3,12,10,7,2] [13] [] t195704 = true := by
  decide +kernel
def t195703 : CertTree := (.conflictDup 4 7 7 9)
theorem t195703_ok : checkTreeNode 12 85 14 [1,5,0,4,12,8,3,13,10,7,2] [] [] t195703 = true := by
  decide +kernel
def t195702 : CertTree := (.conflictDup 0 3 8 11)
theorem t195702_ok : checkTreeNode 12 85 14 [1,5,13,4,12,8,3,0,10,7,2] [] [] t195702 = true := by
  decide +kernel
def t195701 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195701_ok : checkTreeNode 12 85 14 [1,5,0,4,12,8,3,0,10,7,2] [13] [] t195701 = true := by
  decide +kernel
def t195700 : CertTree := (.branch false t205713 [(2,t205714),(8,t205715)])
theorem t195700_ok : checkTreeNode 12 85 14 [1,5,0,4,12,8,3,10,0,7,2] [] [] t195700 = true := by
  dsimp only [t195700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205713_ok,t205714_ok,t205715_ok]
  decide +kernel
def t195699 : CertTree := (.conflictDup 3 6 8 11)
theorem t195699_ok : checkTreeNode 12 85 14 [1,5,0,4,10,8,3,12,13,7,2] [] [] t195699 = true := by
  decide +kernel
def t195698 : CertTree := (.conflictDup 0 4 5 8)
theorem t195698_ok : checkTreeNode 12 85 14 [1,5,13,4,10,8,3,12,0,7,2] [] [] t195698 = true := by
  decide +kernel
def t195697 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t195697_ok : checkTreeNode 12 85 14 [1,5,0,4,10,8,3,12,0,7,2] [13] [] t195697 = true := by
  decide +kernel
def t195696 : CertTree := (.conflictDup 3 7 7 10)
theorem t195696_ok : checkTreeNode 12 85 14 [1,5,0,4,8,13,3,11,10,7,2] [] [] t195696 = true := by
  decide +kernel
def t195695 : CertTree := (.conflictDup 0 3 8 11)
theorem t195695_ok : checkTreeNode 12 85 14 [1,5,13,4,8,0,3,11,10,7,2] [] [] t195695 = true := by
  decide +kernel
def t195694 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195694_ok : checkTreeNode 12 85 14 [1,5,0,4,8,0,3,11,10,7,2] [13] [] t195694 = true := by
  decide +kernel
def t195693 : CertTree := (.branch false t205710 [(2,t205711),(5,t205712)])
theorem t195693_ok : checkTreeNode 12 85 14 [1,5,0,4,8,0,3,10,11,7,2] [] [] t195693 = true := by
  dsimp only [t195693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205710_ok,t205711_ok,t205712_ok]
  decide +kernel
def t195692 : CertTree := (.advance 5 7 t205709)
theorem t195692_ok : checkTreeNode 12 85 14 [1,5,0,4,8,11,3,10,0,7,2] [] [] t195692 = true := by
  dsimp only [t195692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205709_ok]
  decide +kernel
def t195691 : CertTree := (.advance 6 8 t205708)
theorem t195691_ok : checkTreeNode 12 85 14 [1,5,0,4,8,10,3,11,0,7,2] [] [] t195691 = true := by
  dsimp only [t195691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205708_ok]
  decide +kernel
def t195690 : CertTree := (.conflictDup 3 6 6 9)
theorem t195690_ok : checkTreeNode 12 85 14 [1,5,0,4,7,13,3,12,9,8,2] [] [] t195690 = true := by
  decide +kernel
def t195689 : CertTree := (.conflictDup 0 3 8 11)
theorem t195689_ok : checkTreeNode 12 85 14 [1,5,13,4,7,0,3,12,9,8,2] [] [] t195689 = true := by
  decide +kernel
def t195688 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195688_ok : checkTreeNode 12 85 14 [1,5,0,4,7,0,3,12,9,8,2] [13] [] t195688 = true := by
  decide +kernel
def t195687 : CertTree := (.conflictDup 3 7 8 11)
theorem t195687_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,3,0,13,8,2] [] [] t195687 = true := by
  decide +kernel
def t195686 : CertTree := (.conflictDup 4 6 6 8)
theorem t195686_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,3,13,0,8,2] [] [] t195686 = true := by
  decide +kernel
def t195685 : CertTree := (.conflictDup 0 3 4 7)
theorem t195685_ok : checkTreeNode 12 85 14 [1,5,13,4,7,9,3,0,0,8,2] [] [] t195685 = true := by
  decide +kernel
def t195684 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t195684_ok : checkTreeNode 12 85 14 [1,5,0,4,7,9,3,0,0,8,2] [13] [] t195684 = true := by
  decide +kernel
def t175112 : CertTree := (.conflictDup 5 8 8 11)
theorem t175112_ok : checkTreeNode 12 85 13 [1,5,0,4,0,10,3,8,12,7,2] [] [] t175112 = true := by
  decide +kernel
def t175111 : CertTree := (.advance 5 7 t195716)
theorem t175111_ok : checkTreeNode 12 85 13 [1,5,0,4,12,10,3,8,0,7,2] [] [] t175111 = true := by
  dsimp only [t175111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195716_ok]
  decide +kernel
def t175110 : CertTree := (.conflictDup 1 4 5 8)
theorem t175110_ok : checkTreeNode 12 85 13 [1,5,12,4,0,10,3,8,0,7,2] [] [] t175110 = true := by
  decide +kernel
def t175109 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175109_ok : checkTreeNode 12 85 13 [1,5,0,4,0,10,3,8,0,7,2] [12] [] t175109 = true := by
  decide +kernel
def t175108 : CertTree := (.branch false t195713 [(2,t195714),(5,t195715)])
theorem t175108_ok : checkTreeNode 12 85 13 [1,5,0,4,10,0,3,8,12,7,2] [] [] t175108 = true := by
  dsimp only [t175108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195713_ok,t195714_ok,t195715_ok]
  decide +kernel
def t175107 : CertTree := (.branch false t195710 [(2,t195711),(8,t195712)])
theorem t175107_ok : checkTreeNode 12 85 13 [1,5,0,4,10,12,3,8,0,7,2] [] [] t175107 = true := by
  dsimp only [t175107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195710_ok,t195711_ok,t195712_ok]
  decide +kernel
def t175106 : CertTree := (.branch false t195707 [(5,t195708),(8,t195709)])
theorem t175106_ok : checkTreeNode 12 85 13 [1,5,12,4,10,0,3,8,0,7,2] [] [] t175106 = true := by
  dsimp only [t175106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195707_ok,t195708_ok,t195709_ok]
  decide +kernel
def t175105 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t175105_ok : checkTreeNode 12 85 13 [1,5,0,4,10,0,3,8,0,7,2] [12] [] t175105 = true := by
  decide +kernel
def t175104 : CertTree := (.branch false t195704 [(2,t195705),(4,t195706)])
theorem t175104_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,3,12,10,7,2] [] [] t175104 = true := by
  dsimp only [t175104, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195704_ok,t195705_ok,t195706_ok]
  decide +kernel
def t175103 : CertTree := (.branch false t195701 [(2,t195702),(7,t195703)])
theorem t175103_ok : checkTreeNode 12 85 13 [1,5,0,4,12,8,3,0,10,7,2] [] [] t175103 = true := by
  dsimp only [t175103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195701_ok,t195702_ok,t195703_ok]
  decide +kernel
def t175102 : CertTree := (.conflictDup 1 3 8 10)
theorem t175102_ok : checkTreeNode 12 85 13 [1,5,12,4,0,8,3,0,10,7,2] [] [] t175102 = true := by
  decide +kernel
def t175101 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175101_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,3,0,10,7,2] [12] [] t175101 = true := by
  decide +kernel
def t175100 : CertTree := (.conflictDup 5 8 8 11)
theorem t175100_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,3,10,12,7,2] [] [] t175100 = true := by
  decide +kernel
def t175099 : CertTree := (.advance 6 8 t195700)
theorem t175099_ok : checkTreeNode 12 85 13 [1,5,0,4,12,8,3,10,0,7,2] [] [] t175099 = true := by
  dsimp only [t175099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195700_ok]
  decide +kernel
def t175098 : CertTree := (.conflictDup 1 4 5 8)
theorem t175098_ok : checkTreeNode 12 85 13 [1,5,12,4,0,8,3,10,0,7,2] [] [] t175098 = true := by
  decide +kernel
def t175097 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t175097_ok : checkTreeNode 12 85 13 [1,5,0,4,0,8,3,10,0,7,2] [12] [] t175097 = true := by
  decide +kernel
def t175096 : CertTree := (.conflictDup 4 7 8 11)
theorem t175096_ok : checkTreeNode 12 85 13 [1,5,0,4,10,8,3,0,12,7,2] [] [] t175096 = true := by
  decide +kernel
def t175095 : CertTree := (.branch false t195697 [(2,t195698),(8,t195699)])
theorem t175095_ok : checkTreeNode 12 85 13 [1,5,0,4,10,8,3,12,0,7,2] [] [] t175095 = true := by
  dsimp only [t175095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195697_ok,t195698_ok,t195699_ok]
  decide +kernel
def t175094 : CertTree := (.conflictDup 1 4 4 7)
theorem t175094_ok : checkTreeNode 12 85 13 [1,5,12,4,10,8,3,0,0,7,2] [] [] t175094 = true := by
  decide +kernel
def t175093 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175093_ok : checkTreeNode 12 85 13 [1,5,0,4,10,8,3,0,0,7,2] [12] [] t175093 = true := by
  decide +kernel
def t175092 : CertTree := (.branch false t195694 [(2,t195695),(5,t195696)])
theorem t175092_ok : checkTreeNode 12 85 13 [1,5,0,4,8,0,3,11,10,7,2] [] [] t175092 = true := by
  dsimp only [t175092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195694_ok,t195695_ok,t195696_ok]
  decide +kernel
def t175091 : CertTree := (.advance 6 8 t195693)
theorem t175091_ok : checkTreeNode 12 85 13 [1,5,0,4,8,0,3,10,11,7,2] [] [] t175091 = true := by
  dsimp only [t175091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195693_ok]
  decide +kernel
def t175090 : CertTree := (.advance 6 8 t195692)
theorem t175090_ok : checkTreeNode 12 85 13 [1,5,0,4,8,11,3,10,0,7,2] [] [] t175090 = true := by
  dsimp only [t175090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195692_ok]
  decide +kernel
def t175089 : CertTree := (.advance 5 7 t195691)
theorem t175089_ok : checkTreeNode 12 85 13 [1,5,0,4,8,10,3,11,0,7,2] [] [] t175089 = true := by
  dsimp only [t175089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195691_ok]
  decide +kernel
def t175088 : CertTree := (.conflictDup 6 8 8 10)
theorem t175088_ok : checkTreeNode 12 85 13 [1,5,0,4,9,11,3,12,7,8,2] [] [] t175088 = true := by
  decide +kernel
def t175087 : CertTree := (.conflictDup 1 3 8 11)
theorem t175087_ok : checkTreeNode 12 85 13 [1,5,12,4,9,11,3,0,7,8,2] [] [] t175087 = true := by
  decide +kernel
def t175086 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t175086_ok : checkTreeNode 12 85 13 [1,5,0,4,9,11,3,0,7,8,2] [12] [] t175086 = true := by
  decide +kernel
def t175085 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t175085_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,3,12,8,9,2] [] [] t175085 = true := by
  decide +kernel
def t175084 : CertTree := (.conflictDup 4 6 8 11)
theorem t175084_ok : checkTreeNode 12 85 13 [1,5,0,4,12,7,3,0,8,9,2] [] [] t175084 = true := by
  decide +kernel
def t175083 : CertTree := (.conflictDup 1 3 8 10)
theorem t175083_ok : checkTreeNode 12 85 13 [1,5,12,4,0,7,3,0,8,9,2] [] [] t175083 = true := by
  decide +kernel
def t175082 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175082_ok : checkTreeNode 12 85 13 [1,5,0,4,0,7,3,0,8,9,2] [12] [] t175082 = true := by
  decide +kernel
def t175081 : CertTree := (.branch false t195688 [(2,t195689),(5,t195690)])
theorem t175081_ok : checkTreeNode 12 85 13 [1,5,0,4,7,0,3,12,9,8,2] [] [] t175081 = true := by
  dsimp only [t175081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195688_ok,t195689_ok,t195690_ok]
  decide +kernel
def t175080 : CertTree := (.conflictDup 4 6 8 11)
theorem t175080_ok : checkTreeNode 12 85 13 [1,5,0,4,7,12,3,0,9,8,2] [] [] t175080 = true := by
  decide +kernel
def t175079 : CertTree := (.conflictDup 1 3 8 10)
theorem t175079_ok : checkTreeNode 12 85 13 [1,5,12,4,7,0,3,0,9,8,2] [] [] t175079 = true := by
  decide +kernel
def t175078 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175078_ok : checkTreeNode 12 85 13 [1,5,0,4,7,0,3,0,9,8,2] [12] [] t175078 = true := by
  decide +kernel
def t175077 : CertTree := (.branch false t195684 [(2,t195685),(7,t195686),(8,t195687)])
theorem t175077_ok : checkTreeNode 12 85 13 [1,5,0,4,7,9,3,0,0,8,2] [] [] t175077 = true := by
  dsimp only [t175077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195684_ok,t195685_ok,t195686_ok,t195687_ok]
  decide +kernel
def t141403 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t141403_ok : checkTreeNode 12 85 12 [1,5,0,4,0,10,3,11,8,7,2] [] [] t141403 = true := by
  decide +kernel
def t141402 : CertTree := (.conflictDup 3 5 8 10)
theorem t141402_ok : checkTreeNode 12 85 12 [1,5,0,4,11,10,3,0,8,7,2] [] [] t141402 = true := by
  decide +kernel
def t141401 : CertTree := (.conflictDup 0 3 8 11)
theorem t141401_ok : checkTreeNode 12 85 12 [1,5,11,4,0,10,3,0,8,7,2] [] [] t141401 = true := by
  decide +kernel
def t141400 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141400_ok : checkTreeNode 12 85 12 [1,5,0,4,0,10,3,0,8,7,2] [11] [] t141400 = true := by
  decide +kernel
def t141399 : CertTree := (.conflictDup 3 5 6 8)
theorem t141399_ok : checkTreeNode 12 85 12 [1,5,0,4,10,0,3,11,8,7,2] [] [] t141399 = true := by
  decide +kernel
def t141398 : CertTree := (.conflictDup 3 5 5 7)
theorem t141398_ok : checkTreeNode 12 85 12 [1,5,0,4,10,11,3,0,8,7,2] [] [] t141398 = true := by
  decide +kernel
def t141397 : CertTree := (.conflictDup 0 3 8 11)
theorem t141397_ok : checkTreeNode 12 85 12 [1,5,11,4,10,0,3,0,8,7,2] [] [] t141397 = true := by
  decide +kernel
def t141396 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141396_ok : checkTreeNode 12 85 12 [1,5,0,4,10,0,3,0,8,7,2] [11] [] t141396 = true := by
  decide +kernel
def t141395 : CertTree := (.branch false t175109 [(2,t175110),(4,t175111),(8,t175112)])
theorem t141395_ok : checkTreeNode 12 85 12 [1,5,0,4,0,10,3,8,0,7,2] [] [] t141395 = true := by
  dsimp only [t141395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175109_ok,t175110_ok,t175111_ok,t175112_ok]
  decide +kernel
def t141394 : CertTree := (.branch false t175105 [(2,t175106),(5,t175107),(8,t175108)])
theorem t141394_ok : checkTreeNode 12 85 12 [1,5,0,4,10,0,3,8,0,7,2] [] [] t141394 = true := by
  dsimp only [t141394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175105_ok,t175106_ok,t175107_ok,t175108_ok]
  decide +kernel
def t141393 : CertTree := (.branch false t175101 [(2,t175102),(4,t175103),(7,t175104)])
theorem t141393_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,3,0,10,7,2] [] [] t141393 = true := by
  dsimp only [t141393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175101_ok,t175102_ok,t175103_ok,t175104_ok]
  decide +kernel
def t141392 : CertTree := (.branch false t175097 [(2,t175098),(4,t175099),(8,t175100)])
theorem t141392_ok : checkTreeNode 12 85 12 [1,5,0,4,0,8,3,10,0,7,2] [] [] t141392 = true := by
  dsimp only [t141392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175097_ok,t175098_ok,t175099_ok,t175100_ok]
  decide +kernel
def t141391 : CertTree := (.branch false t175093 [(2,t175094),(7,t175095),(8,t175096)])
theorem t141391_ok : checkTreeNode 12 85 12 [1,5,0,4,10,8,3,0,0,7,2] [] [] t141391 = true := by
  dsimp only [t141391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175093_ok,t175094_ok,t175095_ok,t175096_ok]
  decide +kernel
def t141390 : CertTree := (.advance 3 5 t175092)
theorem t141390_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,3,11,10,7,2] [] [] t141390 = true := by
  dsimp only [t141390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175092_ok]
  decide +kernel
def t141389 : CertTree := (.conflictDup 4 6 8 11)
theorem t141389_ok : checkTreeNode 12 85 12 [1,5,0,4,8,11,3,0,10,7,2] [] [] t141389 = true := by
  decide +kernel
def t141388 : CertTree := (.conflictDup 0 3 8 10)
theorem t141388_ok : checkTreeNode 12 85 12 [1,5,11,4,8,0,3,0,10,7,2] [] [] t141388 = true := by
  decide +kernel
def t141387 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141387_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,3,0,10,7,2] [11] [] t141387 = true := by
  decide +kernel
def t141386 : CertTree := (.advance 3 5 t175091)
theorem t141386_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,3,10,11,7,2] [] [] t141386 = true := by
  dsimp only [t141386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175091_ok]
  decide +kernel
def t141385 : CertTree := (.advance 3 5 t175090)
theorem t141385_ok : checkTreeNode 12 85 12 [1,5,0,4,8,11,3,10,0,7,2] [] [] t141385 = true := by
  dsimp only [t141385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175090_ok]
  decide +kernel
def t141384 : CertTree := (.dual 10000 [(833,p 0x5cb4a05a4e4483143988),(417,p 0x5ca4a04a4e4483143988)] [])
theorem t141384_ok : checkTreeNode 12 85 12 [1,5,11,4,8,0,3,10,0,7,2] [] [] t141384 = true := by
  decide +kernel
def t141383 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t141383_ok : checkTreeNode 12 85 12 [1,5,0,4,8,0,3,10,0,7,2] [11] [] t141383 = true := by
  decide +kernel
def t141382 : CertTree := (.conflictDup 4 6 8 10)
theorem t141382_ok : checkTreeNode 12 85 12 [1,5,0,4,8,10,3,0,11,7,2] [] [] t141382 = true := by
  decide +kernel
def t141381 : CertTree := (.advance 3 5 t175089)
theorem t141381_ok : checkTreeNode 12 85 12 [1,5,0,4,8,10,3,11,0,7,2] [] [] t141381 = true := by
  dsimp only [t141381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175089_ok]
  decide +kernel
def t141380 : CertTree := (.conflictDup 0 4 4 7)
theorem t141380_ok : checkTreeNode 12 85 12 [1,5,11,4,8,10,3,0,0,7,2] [] [] t141380 = true := by
  decide +kernel
def t141379 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t141379_ok : checkTreeNode 12 85 12 [1,5,0,4,8,10,3,0,0,7,2] [11] [] t141379 = true := by
  decide +kernel
def t141378 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t141378_ok : checkTreeNode 12 85 12 [1,5,0,4,0,9,3,11,7,8,2] [] [] t141378 = true := by
  decide +kernel
def t141377 : CertTree := (.conflictDup 3 5 8 10)
theorem t141377_ok : checkTreeNode 12 85 12 [1,5,0,4,11,9,3,0,7,8,2] [] [] t141377 = true := by
  decide +kernel
def t141376 : CertTree := (.conflictDup 0 3 8 11)
theorem t141376_ok : checkTreeNode 12 85 12 [1,5,11,4,0,9,3,0,7,8,2] [] [] t141376 = true := by
  decide +kernel
def t141375 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141375_ok : checkTreeNode 12 85 12 [1,5,0,4,0,9,3,0,7,8,2] [11] [] t141375 = true := by
  decide +kernel
def t141374 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t141374_ok : checkTreeNode 12 85 12 [1,5,0,4,9,0,3,11,7,8,2] [] [] t141374 = true := by
  decide +kernel
def t141373 : CertTree := (.branch false t175086 [(2,t175087),(7,t175088)])
theorem t141373_ok : checkTreeNode 12 85 12 [1,5,0,4,9,11,3,0,7,8,2] [] [] t141373 = true := by
  dsimp only [t141373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175086_ok,t175087_ok,t175088_ok]
  decide +kernel
def t141372 : CertTree := (.conflictDup 0 3 8 11)
theorem t141372_ok : checkTreeNode 12 85 12 [1,5,11,4,9,0,3,0,7,8,2] [] [] t141372 = true := by
  decide +kernel
def t141371 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141371_ok : checkTreeNode 12 85 12 [1,5,0,4,9,0,3,0,7,8,2] [11] [] t141371 = true := by
  decide +kernel
def t141370 : CertTree := (.branch false t175082 [(2,t175083),(4,t175084),(7,t175085)])
theorem t141370_ok : checkTreeNode 12 85 12 [1,5,0,4,0,7,3,0,8,9,2] [] [] t141370 = true := by
  dsimp only [t141370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175082_ok,t175083_ok,t175084_ok,t175085_ok]
  decide +kernel
def t141369 : CertTree := (.branch false t175078 [(2,t175079),(5,t175080),(7,t175081)])
theorem t141369_ok : checkTreeNode 12 85 12 [1,5,0,4,7,0,3,0,9,8,2] [] [] t141369 = true := by
  dsimp only [t141369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175078_ok,t175079_ok,t175080_ok,t175081_ok]
  decide +kernel
def t141368 : CertTree := (.advance 5 7 t175077)
theorem t141368_ok : checkTreeNode 12 85 12 [1,5,0,4,7,9,3,0,0,8,2] [] [] t141368 = true := by
  dsimp only [t141368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175077_ok]
  decide +kernel
def t102416 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t102416_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,3,10,8,7,2] [] [] t102416 = true := by
  decide +kernel
def t102415 : CertTree := (.branch false t141400 [(2,t141401),(4,t141402),(7,t141403)])
theorem t102415_ok : checkTreeNode 12 85 11 [1,5,0,4,0,10,3,0,8,7,2] [] [] t102415 = true := by
  dsimp only [t102415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141400_ok,t141401_ok,t141402_ok,t141403_ok]
  decide +kernel
def t102414 : CertTree := (.branch false t141396 [(2,t141397),(5,t141398),(7,t141399)])
theorem t102414_ok : checkTreeNode 12 85 11 [1,5,0,4,10,0,3,0,8,7,2] [] [] t102414 = true := by
  dsimp only [t102414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141396_ok,t141397_ok,t141398_ok,t141399_ok]
  decide +kernel
def t102413 : CertTree := (.conflictDup 1 3 8 10)
theorem t102413_ok : checkTreeNode 12 85 11 [1,5,10,4,0,0,3,0,8,7,2] [] [] t102413 = true := by
  decide +kernel
def t102412 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102412_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,3,0,8,7,2] [10] [] t102412 = true := by
  decide +kernel
def t102411 : CertTree := (.dual 7 [(1,p 0x89e39482c418820c2)] [])
theorem t102411_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,3,8,10,7,2] [] [] t102411 = true := by
  decide +kernel
def t102410 : CertTree := (.advance 6 8 t141395)
theorem t102410_ok : checkTreeNode 12 85 11 [1,5,0,4,0,10,3,8,0,7,2] [] [] t102410 = true := by
  dsimp only [t102410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141395_ok]
  decide +kernel
def t102409 : CertTree := (.advance 6 8 t141394)
theorem t102409_ok : checkTreeNode 12 85 11 [1,5,0,4,10,0,3,8,0,7,2] [] [] t102409 = true := by
  dsimp only [t102409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141394_ok]
  decide +kernel
def t102408 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t102408_ok : checkTreeNode 12 85 11 [1,5,10,4,0,0,3,8,0,7,2] [] [] t102408 = true := by
  decide +kernel
def t102407 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t102407_ok : checkTreeNode 12 85 11 [1,5,0,4,0,0,3,8,0,7,2] [10] [] t102407 = true := by
  decide +kernel
def t102406 : CertTree := (.advance 5 7 t141393)
theorem t102406_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,3,0,10,7,2] [] [] t102406 = true := by
  dsimp only [t102406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141393_ok]
  decide +kernel
def t102405 : CertTree := (.advance 5 7 t141392)
theorem t102405_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,3,10,0,7,2] [] [] t102405 = true := by
  dsimp only [t102405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141392_ok]
  decide +kernel
def t102404 : CertTree := (.advance 5 7 t141391)
theorem t102404_ok : checkTreeNode 12 85 11 [1,5,0,4,10,8,3,0,0,7,2] [] [] t102404 = true := by
  dsimp only [t102404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141391_ok]
  decide +kernel
def t102403 : CertTree := (.dual 10001 [(833,p 0xba6420e21061a2948),(834,p 0x5d121071a2948),(833,p 0x5d12107162948),(1667,p 0x4d12107162948)] [])
theorem t102403_ok : checkTreeNode 12 85 11 [1,5,10,4,0,8,3,0,0,7,2] [] [] t102403 = true := by
  decide +kernel
def t102402 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t102402_ok : checkTreeNode 12 85 11 [1,5,0,4,0,8,3,0,0,7,2] [10] [] t102402 = true := by
  decide +kernel
def t102401 : CertTree := (.branch false t141387 [(2,t141388),(5,t141389),(7,t141390)])
theorem t102401_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,3,0,10,7,2] [] [] t102401 = true := by
  dsimp only [t102401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141387_ok,t141388_ok,t141389_ok,t141390_ok]
  decide +kernel
def t102400 : CertTree := (.branch false t141383 [(2,t141384),(5,t141385),(8,t141386)])
theorem t102400_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,3,10,0,7,2] [] [] t102400 = true := by
  dsimp only [t102400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141383_ok,t141384_ok,t141385_ok,t141386_ok]
  decide +kernel
def t102399 : CertTree := (.branch false t141379 [(2,t141380),(7,t141381),(8,t141382)])
theorem t102399_ok : checkTreeNode 12 85 11 [1,5,0,4,8,10,3,0,0,7,2] [] [] t102399 = true := by
  dsimp only [t102399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141379_ok,t141380_ok,t141381_ok,t141382_ok]
  decide +kernel
def t102398 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t102398_ok : checkTreeNode 12 85 11 [1,5,10,4,8,0,3,0,0,7,2] [] [] t102398 = true := by
  decide +kernel
def t102397 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102397_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,3,0,0,7,2] [10] [] t102397 = true := by
  decide +kernel
def t102396 : CertTree := (.branch false t141375 [(2,t141376),(4,t141377),(7,t141378)])
theorem t102396_ok : checkTreeNode 12 85 11 [1,5,0,4,0,9,3,0,7,8,2] [] [] t102396 = true := by
  dsimp only [t102396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141375_ok,t141376_ok,t141377_ok,t141378_ok]
  decide +kernel
def t102395 : CertTree := (.branch false t141371 [(2,t141372),(5,t141373),(7,t141374)])
theorem t102395_ok : checkTreeNode 12 85 11 [1,5,0,4,9,0,3,0,7,8,2] [] [] t102395 = true := by
  dsimp only [t102395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141371_ok,t141372_ok,t141373_ok,t141374_ok]
  decide +kernel
def t102394 : CertTree := (.conflictDup 4 6 8 10)
theorem t102394_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,3,0,7,10,2] [] [] t102394 = true := by
  decide +kernel
def t102393 : CertTree := (.conflictDup 4 6 7 9)
theorem t102393_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,3,10,7,0,2] [] [] t102393 = true := by
  decide +kernel
def t102392 : CertTree := (.conflictDup 0 4 4 7)
theorem t102392_ok : checkTreeNode 12 85 11 [1,5,10,4,9,8,3,0,7,0,2] [] [] t102392 = true := by
  decide +kernel
def t102391 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102391_ok : checkTreeNode 12 85 11 [1,5,0,4,9,8,3,0,7,0,2] [10] [] t102391 = true := by
  decide +kernel
def t102390 : CertTree := (.dual 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] [])
theorem t102390_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,3,10,7,9,2] [] [] t102390 = true := by
  decide +kernel
def t102389 : CertTree := (.conflictDup 4 6 8 11)
theorem t102389_ok : checkTreeNode 12 85 11 [1,5,0,4,8,10,3,0,7,9,2] [] [] t102389 = true := by
  decide +kernel
def t102388 : CertTree := (.conflictDup 0 3 8 10)
theorem t102388_ok : checkTreeNode 12 85 11 [1,5,10,4,8,0,3,0,7,9,2] [] [] t102388 = true := by
  decide +kernel
def t102387 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t102387_ok : checkTreeNode 12 85 11 [1,5,0,4,8,0,3,0,7,9,2] [10] [] t102387 = true := by
  decide +kernel
def t102386 : CertTree := (.advance 9 11 t141370)
theorem t102386_ok : checkTreeNode 12 85 11 [1,5,0,4,0,7,3,0,8,9,2] [] [] t102386 = true := by
  dsimp only [t102386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141370_ok]
  decide +kernel
def t102385 : CertTree := (.advance 3 5 t141369)
theorem t102385_ok : checkTreeNode 12 85 11 [1,5,0,4,7,0,3,0,9,8,2] [] [] t102385 = true := by
  dsimp only [t102385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141369_ok]
  decide +kernel
def t102384 : CertTree := (.advance 3 5 t141368)
theorem t102384_ok : checkTreeNode 12 85 11 [1,5,0,4,7,9,3,0,0,8,2] [] [] t102384 = true := by
  dsimp only [t102384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141368_ok]
  decide +kernel
def t64394 : CertTree := (.branch false t102412 [(2,t102413),(4,t102414),(5,t102415),(7,t102416)])
theorem t64394_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,3,0,8,7,2] [] [] t64394 = true := by
  dsimp only [t64394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102412_ok,t102413_ok,t102414_ok,t102415_ok,t102416_ok]
  decide +kernel
def t64393 : CertTree := (.branch false t102407 [(2,t102408),(4,t102409),(5,t102410),(8,t102411)])
theorem t64393_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,3,8,0,7,2] [] [] t64393 = true := by
  dsimp only [t64393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102407_ok,t102408_ok,t102409_ok,t102410_ok,t102411_ok]
  decide +kernel
def t64392 : CertTree := (.branch false t102402 [(2,t102403),(4,t102404),(7,t102405),(8,t102406)])
theorem t64392_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,0,0,7,2] [] [] t64392 = true := by
  dsimp only [t64392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102402_ok,t102403_ok,t102404_ok,t102405_ok,t102406_ok]
  decide +kernel
def t64391 : CertTree := (.branch false t102397 [(2,t102398),(5,t102399),(7,t102400),(8,t102401)])
theorem t64391_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,3,0,0,7,2] [] [] t64391 = true := by
  dsimp only [t64391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102397_ok,t102398_ok,t102399_ok,t102400_ok,t102401_ok]
  decide +kernel
def t64390 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t64390_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,3,9,7,8,2] [] [] t64390 = true := by
  decide +kernel
def t64389 : CertTree := (.advance 9 11 t102396)
theorem t64389_ok : checkTreeNode 12 85 10 [1,5,0,4,0,9,3,0,7,8,2] [] [] t64389 = true := by
  dsimp only [t64389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102396_ok]
  decide +kernel
def t64388 : CertTree := (.advance 9 11 t102395)
theorem t64388_ok : checkTreeNode 12 85 10 [1,5,0,4,9,0,3,0,7,8,2] [] [] t64388 = true := by
  dsimp only [t64388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102395_ok]
  decide +kernel
def t64387 : CertTree := (.conflictDup 0 3 8 10)
theorem t64387_ok : checkTreeNode 12 85 10 [1,5,9,4,0,0,3,0,7,8,2] [] [] t64387 = true := by
  decide +kernel
def t64386 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64386_ok : checkTreeNode 12 85 10 [1,5,0,4,0,0,3,0,7,8,2] [9] [] t64386 = true := by
  decide +kernel
def t64385 : CertTree := (.conflictDup 5 7 9 11)
theorem t64385_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,0,7,9,2] [] [] t64385 = true := by
  decide +kernel
def t64384 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64384_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,9,7,0,2] [] [] t64384 = true := by
  decide +kernel
def t64383 : CertTree := (.branch false t102391 [(2,t102392),(7,t102393),(9,t102394)])
theorem t64383_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,3,0,7,0,2] [] [] t64383 = true := by
  dsimp only [t64383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102391_ok,t102392_ok,t102393_ok,t102394_ok]
  decide +kernel
def t64382 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64382_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,3,0,7,0,2] [] [] t64382 = true := by
  decide +kernel
def t64381 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64381_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,0,7,0,2] [9] [] t64381 = true := by
  decide +kernel
def t64380 : CertTree := (.branch false t102387 [(2,t102388),(5,t102389),(7,t102390)])
theorem t64380_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,3,0,7,9,2] [] [] t64380 = true := by
  dsimp only [t64380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102387_ok,t102388_ok,t102389_ok,t102390_ok]
  decide +kernel
def t64379 : CertTree := (.conflictDup 3 5 6 8)
theorem t64379_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,3,9,7,0,2] [] [] t64379 = true := by
  decide +kernel
def t64378 : CertTree := (.conflictDup 3 5 5 7)
theorem t64378_ok : checkTreeNode 12 85 10 [1,5,0,4,8,9,3,0,7,0,2] [] [] t64378 = true := by
  decide +kernel
def t64377 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64377_ok : checkTreeNode 12 85 10 [1,5,9,4,8,0,3,0,7,0,2] [] [] t64377 = true := by
  decide +kernel
def t64376 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64376_ok : checkTreeNode 12 85 10 [1,5,0,4,8,0,3,0,7,0,2] [9] [] t64376 = true := by
  decide +kernel
def t64375 : CertTree := (.conflictDup 5 7 9 11)
theorem t64375_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,7,0,9,2] [] [] t64375 = true := by
  decide +kernel
def t64374 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64374_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,7,9,0,2] [] [] t64374 = true := by
  decide +kernel
def t64373 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64373_ok : checkTreeNode 12 85 10 [1,5,0,4,9,8,3,7,0,0,2] [] [] t64373 = true := by
  decide +kernel
def t64372 : CertTree := (.conflictDup 1 4 5 8)
theorem t64372_ok : checkTreeNode 12 85 10 [1,5,9,4,0,8,3,7,0,0,2] [] [] t64372 = true := by
  decide +kernel
def t64371 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64371_ok : checkTreeNode 12 85 10 [1,5,0,4,0,8,3,7,0,0,2] [9] [] t64371 = true := by
  decide +kernel
def t64370 : CertTree := (.advance 5 7 t102386)
theorem t64370_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,3,0,8,9,2] [] [] t64370 = true := by
  dsimp only [t64370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102386_ok]
  decide +kernel
def t64369 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64369_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,3,9,8,0,2] [] [] t64369 = true := by
  decide +kernel
def t64368 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2),(3666,p 0x5294)] [])
theorem t64368_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,3,0,8,0,2] [] [] t64368 = true := by
  decide +kernel
def t64367 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64367_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,3,0,8,0,2] [] [] t64367 = true := by
  decide +kernel
def t64366 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64366_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,3,0,8,0,2] [9] [] t64366 = true := by
  decide +kernel
def t64365 : CertTree := (.conflictDup 6 8 9 11)
theorem t64365_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,3,8,0,9,2] [] [] t64365 = true := by
  decide +kernel
def t64364 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64364_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,3,8,9,0,2] [] [] t64364 = true := by
  decide +kernel
def t64363 : CertTree := (.dual 40 [(2,p 0xbae5a502d271693094944a483c718838c2),(1,p 0xbae4a5024418820c2),(4,p 0x5c94a418c6),(4,p 0x2e4a52)] [])
theorem t64363_ok : checkTreeNode 12 85 10 [1,5,0,4,9,7,3,8,0,0,2] [] [] t64363 = true := by
  decide +kernel
def t64362 : CertTree := (.conflictDup 1 4 5 8)
theorem t64362_ok : checkTreeNode 12 85 10 [1,5,9,4,0,7,3,8,0,0,2] [] [] t64362 = true := by
  decide +kernel
def t64361 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64361_ok : checkTreeNode 12 85 10 [1,5,0,4,0,7,3,8,0,0,2] [9] [] t64361 = true := by
  decide +kernel
def t64360 : CertTree := (.advance 9 11 t102385)
theorem t64360_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,3,0,9,8,2] [] [] t64360 = true := by
  dsimp only [t64360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102385_ok]
  decide +kernel
def t64359 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418834518828c2),(527,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t64359_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,3,9,0,8,2] [] [] t64359 = true := by
  decide +kernel
def t64358 : CertTree := (.advance 9 11 t102384)
theorem t64358_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,3,0,0,8,2] [] [] t64358 = true := by
  dsimp only [t64358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102384_ok]
  decide +kernel
def t64357 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t64357_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,3,0,0,8,2] [] [] t64357 = true := by
  decide +kernel
def t64356 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t64356_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,3,0,0,8,2] [9] [] t64356 = true := by
  decide +kernel
def t64355 : CertTree := (.conflictDup 3 5 9 11)
theorem t64355_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,3,0,8,9,2] [] [] t64355 = true := by
  decide +kernel
def t64354 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2),(1,p 0x5294)] [])
theorem t64354_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,3,9,8,0,2] [] [] t64354 = true := by
  decide +kernel
def t64353 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x2e5a924c841c420c2c418820c2),(1731,p 0x5a94)] [])
theorem t64353_ok : checkTreeNode 12 85 10 [1,5,0,4,7,9,3,0,8,0,2] [] [] t64353 = true := by
  decide +kernel
def t64352 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t64352_ok : checkTreeNode 12 85 10 [1,5,9,4,7,0,3,0,8,0,2] [] [] t64352 = true := by
  decide +kernel
def t64351 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64351_ok : checkTreeNode 12 85 10 [1,5,0,4,7,0,3,0,8,0,2] [9] [] t64351 = true := by
  decide +kernel
def t34444 : CertTree := (.advance 9 11 t64394)
theorem t34444_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,0,8,7,2] [] [] t34444 = true := by
  dsimp only [t34444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64394_ok]
  decide +kernel
def t34443 : CertTree := (.advance 9 11 t64393)
theorem t34443_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,8,0,7,2] [] [] t34443 = true := by
  dsimp only [t34443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64393_ok]
  decide +kernel
def t34442 : CertTree := (.advance 9 11 t64392)
theorem t34442_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,3,0,0,7,2] [] [] t34442 = true := by
  dsimp only [t34442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64392_ok]
  decide +kernel
def t34441 : CertTree := (.advance 9 11 t64391)
theorem t34441_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,3,0,0,7,2] [] [] t34441 = true := by
  dsimp only [t34441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64391_ok]
  decide +kernel
def t34440 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t34440_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,3,0,0,7,2] [] [] t34440 = true := by
  decide +kernel
def t34439 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t34439_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,0,0,7,2] [8] [] t34439 = true := by
  decide +kernel
def t34438 : CertTree := (.branch false t64386 [(2,t64387),(4,t64388),(5,t64389),(7,t64390)])
theorem t34438_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,0,7,8,2] [] [] t34438 = true := by
  dsimp only [t34438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64386_ok,t64387_ok,t64388_ok,t64389_ok,t64390_ok]
  decide +kernel
def t34437 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34437_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,8,7,0,2] [] [] t34437 = true := by
  decide +kernel
def t34436 : CertTree := (.branch false t64381 [(2,t64382),(4,t64383),(7,t64384),(9,t64385)])
theorem t34436_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,3,0,7,0,2] [] [] t34436 = true := by
  dsimp only [t34436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64381_ok,t64382_ok,t64383_ok,t64384_ok,t64385_ok]
  decide +kernel
def t34435 : CertTree := (.branch false t64376 [(2,t64377),(5,t64378),(7,t64379),(9,t64380)])
theorem t34435_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,3,0,7,0,2] [] [] t34435 = true := by
  dsimp only [t34435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64376_ok,t64377_ok,t64378_ok,t64379_ok,t64380_ok]
  decide +kernel
def t34434 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34434_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,3,0,7,0,2] [] [] t34434 = true := by
  decide +kernel
def t34433 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t34433_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,0,7,0,2] [8] [] t34433 = true := by
  decide +kernel
def t34432 : CertTree := (.conflictDup 6 8 9 11)
theorem t34432_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,7,0,8,2] [] [] t34432 = true := by
  decide +kernel
def t34431 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34431_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,7,8,0,2] [] [] t34431 = true := by
  decide +kernel
def t34430 : CertTree := (.branch false t64371 [(2,t64372),(4,t64373),(8,t64374),(9,t64375)])
theorem t34430_ok : checkTreeNode 12 85 9 [1,5,0,4,0,8,3,7,0,0,2] [] [] t34430 = true := by
  dsimp only [t34430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64371_ok,t64372_ok,t64373_ok,t64374_ok,t64375_ok]
  decide +kernel
def t34429 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t34429_ok : checkTreeNode 12 85 9 [1,5,0,4,8,0,3,7,0,0,2] [] [] t34429 = true := by
  decide +kernel
def t34428 : CertTree := (.dual 2 [(1,p 0x174c94a07962948)] [])
theorem t34428_ok : checkTreeNode 12 85 9 [1,5,8,4,0,0,3,7,0,0,2] [] [] t34428 = true := by
  decide +kernel
def t34427 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t34427_ok : checkTreeNode 12 85 9 [1,5,0,4,0,0,3,7,0,0,2] [8] [] t34427 = true := by
  decide +kernel
def t34426 : CertTree := (.conflictDup 5 7 9 11)
theorem t34426_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,3,0,0,8,2] [] [] t34426 = true := by
  decide +kernel
def t34425 : CertTree := (.branch false t64366 [(2,t64367),(4,t64368),(7,t64369),(9,t64370)])
theorem t34425_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,3,0,8,0,2] [] [] t34425 = true := by
  dsimp only [t34425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64366_ok,t64367_ok,t64368_ok,t64369_ok,t64370_ok]
  decide +kernel
def t34424 : CertTree := (.branch false t64361 [(2,t64362),(4,t64363),(8,t64364),(9,t64365)])
theorem t34424_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,3,8,0,0,2] [] [] t34424 = true := by
  dsimp only [t34424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64361_ok,t64362_ok,t64363_ok,t64364_ok,t64365_ok]
  decide +kernel
def t34423 : CertTree := (.dual 10005 [(667,p 0x175d72d0716830941442083c718838c2),(1333,p 0x2e4a52)] [])
theorem t34423_ok : checkTreeNode 12 85 9 [1,5,0,4,8,7,3,0,0,0,2] [] [] t34423 = true := by
  decide +kernel
def t34422 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t34422_ok : checkTreeNode 12 85 9 [1,5,8,4,0,7,3,0,0,0,2] [] [] t34422 = true := by
  decide +kernel
def t34421 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t34421_ok : checkTreeNode 12 85 9 [1,5,0,4,0,7,3,0,0,0,2] [8] [] t34421 = true := by
  decide +kernel
def t34420 : CertTree := (.branch false t64356 [(2,t64357),(5,t64358),(7,t64359),(8,t64360)])
theorem t34420_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,3,0,0,8,2] [] [] t34420 = true := by
  dsimp only [t34420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64356_ok,t64357_ok,t64358_ok,t64359_ok,t64360_ok]
  decide +kernel
def t34419 : CertTree := (.branch false t64351 [(2,t64352),(5,t64353),(7,t64354),(9,t64355)])
theorem t34419_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,3,0,8,0,2] [] [] t34419 = true := by
  dsimp only [t34419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64351_ok,t64352_ok,t64353_ok,t64354_ok,t64355_ok]
  decide +kernel
def t34418 : CertTree := (.conflictDup 3 5 6 8)
theorem t34418_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,3,8,0,0,2] [] [] t34418 = true := by
  decide +kernel
def t34417 : CertTree := (.conflictDup 3 5 5 7)
theorem t34417_ok : checkTreeNode 12 85 9 [1,5,0,4,7,8,3,0,0,0,2] [] [] t34417 = true := by
  decide +kernel
def t34416 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t34416_ok : checkTreeNode 12 85 9 [1,5,8,4,7,0,3,0,0,0,2] [] [] t34416 = true := by
  decide +kernel
def t34415 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t34415_ok : checkTreeNode 12 85 9 [1,5,0,4,7,0,3,0,0,0,2] [8] [] t34415 = true := by
  decide +kernel
def t17377 : CertTree := (.branch false t34439 [(2,t34440),(4,t34441),(5,t34442),(7,t34443),(8,t34444)])
theorem t17377_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,3,0,0,7,2] [] [] t17377 = true := by
  dsimp only [t17377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34439_ok,t34440_ok,t34441_ok,t34442_ok,t34443_ok,t34444_ok]
  decide +kernel
def t17376 : CertTree := (.branch false t34433 [(2,t34434),(4,t34435),(5,t34436),(7,t34437),(9,t34438)])
theorem t17376_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,3,0,7,0,2] [] [] t17376 = true := by
  dsimp only [t17376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34433_ok,t34434_ok,t34435_ok,t34436_ok,t34437_ok,t34438_ok]
  decide +kernel
def t17375 : CertTree := (.branch false t34427 [(2,t34428),(4,t34429),(5,t34430),(8,t34431),(9,t34432)])
theorem t17375_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,3,7,0,0,2] [] [] t17375 = true := by
  dsimp only [t17375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34427_ok,t34428_ok,t34429_ok,t34430_ok,t34431_ok,t34432_ok]
  decide +kernel
def t17374 : CertTree := (.branch false t34421 [(2,t34422),(4,t34423),(7,t34424),(8,t34425),(9,t34426)])
theorem t17374_ok : checkTreeNode 12 85 8 [1,5,0,4,0,7,3,0,0,0,2] [] [] t17374 = true := by
  dsimp only [t17374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34421_ok,t34422_ok,t34423_ok,t34424_ok,t34425_ok,t34426_ok]
  decide +kernel
def t17373 : CertTree := (.branch false t34415 [(2,t34416),(5,t34417),(7,t34418),(8,t34419),(9,t34420)])
theorem t17373_ok : checkTreeNode 12 85 8 [1,5,0,4,7,0,3,0,0,0,2] [] [] t17373 = true := by
  dsimp only [t17373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34415_ok,t34416_ok,t34417_ok,t34418_ok,t34419_ok,t34420_ok]
  decide +kernel
def t17372 : CertTree := (.dual 2 [(1,p 0x5d344841c7962948)] [])
theorem t17372_ok : checkTreeNode 12 85 8 [1,5,7,4,0,0,3,0,0,0,2] [] [] t17372 = true := by
  decide +kernel
def t17371 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t17371_ok : checkTreeNode 12 85 8 [1,5,0,4,0,0,3,0,0,0,2] [7] [] t17371 = true := by
  decide +kernel
def t8086 : CertTree := (.branch false t17371 [(2,t17372),(4,t17373),(5,t17374),(7,t17375),(8,t17376),(9,t17377)])
theorem t8086_ok : checkTreeNode 12 85 7 [1,5,0,4,0,0,3,0,0,0,2] [] [] t8086 = true := by
  dsimp only [t8086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17371_ok,t17372_ok,t17373_ok,t17374_ok,t17375_ok,t17376_ok,t17377_ok]
  decide +kernel
def t3077 : CertTree := (.advance 0 2 t8086)
theorem t3077_ok : checkTreeNode 12 85 6 [1,5,0,4,0,0,3,0,0,0,2] [] [] t3077 = true := by
  dsimp only [t3077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8086_ok]
  decide +kernel
end Pure12L85
