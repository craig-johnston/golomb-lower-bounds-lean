import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210639 : CertTree := (.conflictDup 0 4 7 10)
theorem t210639_ok : checkTreeNode 12 85 17 [1,4,14,10,12,8,3,16,6,7,2] [] [] t210639 = true := by
  decide +kernel
def t210638 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210638_ok : checkTreeNode 12 85 17 [1,4,14,10,12,8,3,0,6,7,2] [16] [] t210638 = true := by
  decide +kernel
def t209489 : CertTree := (.branch false t210638 [(7,t210639)])
theorem t209489_ok : checkTreeNode 12 85 16 [1,4,14,10,12,8,3,0,6,7,2] [] [] t209489 = true := by
  dsimp only [t209489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210638_ok,t210639_ok]
  decide +kernel
def t205663 : CertTree := (.conflictDup 3 6 6 10)
theorem t205663_ok : checkTreeNode 12 85 15 [1,4,0,12,10,8,3,14,6,7,2] [] [] t205663 = true := by
  decide +kernel
def t205662 : CertTree := (.conflictDup 1 3 4 6)
theorem t205662_ok : checkTreeNode 12 85 15 [1,4,14,12,10,8,3,0,6,7,2] [] [] t205662 = true := by
  decide +kernel
def t205661 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205661_ok : checkTreeNode 12 85 15 [1,4,0,12,10,8,3,0,6,7,2] [14] [] t205661 = true := by
  decide +kernel
def t205660 : CertTree := (.conflictDup 4 6 7 9)
theorem t205660_ok : checkTreeNode 12 85 15 [1,4,0,10,12,8,3,14,6,7,2] [] [] t205660 = true := by
  decide +kernel
def t205659 : CertTree := (.advance 8 11 t209489)
theorem t205659_ok : checkTreeNode 12 85 15 [1,4,14,10,12,8,3,0,6,7,2] [] [] t205659 = true := by
  dsimp only [t205659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209489_ok]
  decide +kernel
def t205658 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205658_ok : checkTreeNode 12 85 15 [1,4,0,10,12,8,3,0,6,7,2] [14] [] t205658 = true := by
  decide +kernel
def t195567 : CertTree := (.branch false t205661 [(2,t205662),(7,t205663)])
theorem t195567_ok : checkTreeNode 12 85 14 [1,4,0,12,10,8,3,0,6,7,2] [] [] t195567 = true := by
  dsimp only [t195567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205661_ok,t205662_ok,t205663_ok]
  decide +kernel
def t195566 : CertTree := (.branch false t205658 [(2,t205659),(7,t205660)])
theorem t195566_ok : checkTreeNode 12 85 14 [1,4,0,10,12,8,3,0,6,7,2] [] [] t195566 = true := by
  dsimp only [t195566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205658_ok,t205659_ok,t205660_ok]
  decide +kernel
def t195565 : CertTree := (.conflictDup 3 7 7 11)
theorem t195565_ok : checkTreeNode 12 85 14 [1,4,0,8,12,7,3,13,6,9,2] [] [] t195565 = true := by
  decide +kernel
def t195564 : CertTree := (.conflictDup 1 3 8 11)
theorem t195564_ok : checkTreeNode 12 85 14 [1,4,13,8,12,7,3,0,6,9,2] [] [] t195564 = true := by
  decide +kernel
def t195563 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195563_ok : checkTreeNode 12 85 14 [1,4,0,8,12,7,3,0,6,9,2] [13] [] t195563 = true := by
  decide +kernel
def t195562 : CertTree := (.conflictDup 6 8 8 11)
theorem t195562_ok : checkTreeNode 12 85 14 [1,4,0,7,11,9,3,13,6,8,2] [] [] t195562 = true := by
  decide +kernel
def t195561 : CertTree := (.conflictDup 2 4 4 6)
theorem t195561_ok : checkTreeNode 12 85 14 [1,4,13,7,11,9,3,0,6,8,2] [] [] t195561 = true := by
  decide +kernel
def t195560 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t195560_ok : checkTreeNode 12 85 14 [1,4,0,7,11,9,3,0,6,8,2] [13] [] t195560 = true := by
  decide +kernel
def t174887 : CertTree := (.conflictDup 6 8 8 11)
theorem t174887_ok : checkTreeNode 12 85 13 [1,4,0,0,10,8,3,12,6,7,2] [] [] t174887 = true := by
  decide +kernel
def t174886 : CertTree := (.advance 8 10 t195567)
theorem t174886_ok : checkTreeNode 12 85 13 [1,4,0,12,10,8,3,0,6,7,2] [] [] t174886 = true := by
  dsimp only [t174886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195567_ok]
  decide +kernel
def t174885 : CertTree := (.dual 2 [(1,p 0x44841c2108),(1,p 0x2108)] [])
theorem t174885_ok : checkTreeNode 12 85 13 [1,4,12,0,10,8,3,0,6,7,2] [] [] t174885 = true := by
  decide +kernel
def t174884 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t174884_ok : checkTreeNode 12 85 13 [1,4,0,0,10,8,3,0,6,7,2] [12] [] t174884 = true := by
  decide +kernel
def t174883 : CertTree := (.conflictDup 6 8 8 11)
theorem t174883_ok : checkTreeNode 12 85 13 [1,4,0,10,0,8,3,12,6,7,2] [] [] t174883 = true := by
  decide +kernel
def t174882 : CertTree := (.advance 8 10 t195566)
theorem t174882_ok : checkTreeNode 12 85 13 [1,4,0,10,12,8,3,0,6,7,2] [] [] t174882 = true := by
  dsimp only [t174882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195566_ok]
  decide +kernel
def t174881 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t174881_ok : checkTreeNode 12 85 13 [1,4,12,10,0,8,3,0,6,7,2] [] [] t174881 = true := by
  decide +kernel
def t174880 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174880_ok : checkTreeNode 12 85 13 [1,4,0,10,0,8,3,0,6,7,2] [12] [] t174880 = true := by
  decide +kernel
def t174879 : CertTree := (.conflictDup 5 7 8 11)
theorem t174879_ok : checkTreeNode 12 85 13 [1,4,0,10,8,12,3,11,6,7,2] [] [] t174879 = true := by
  decide +kernel
def t174878 : CertTree := (.conflictDup 1 4 7 11)
theorem t174878_ok : checkTreeNode 12 85 13 [1,4,12,10,8,0,3,11,6,7,2] [] [] t174878 = true := by
  decide +kernel
def t174877 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174877_ok : checkTreeNode 12 85 13 [1,4,0,10,8,0,3,11,6,7,2] [12] [] t174877 = true := by
  decide +kernel
def t174876 : CertTree := (.conflictDup 6 8 8 11)
theorem t174876_ok : checkTreeNode 12 85 13 [1,4,0,10,8,11,3,12,6,7,2] [] [] t174876 = true := by
  decide +kernel
def t174875 : CertTree := (.conflictDup 2 4 4 7)
theorem t174875_ok : checkTreeNode 12 85 13 [1,4,12,10,8,11,3,0,6,7,2] [] [] t174875 = true := by
  decide +kernel
def t174874 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174874_ok : checkTreeNode 12 85 13 [1,4,0,10,8,11,3,0,6,7,2] [12] [] t174874 = true := by
  decide +kernel
def t174873 : CertTree := (.conflictDup 5 7 8 11)
theorem t174873_ok : checkTreeNode 12 85 13 [1,4,0,8,10,12,3,11,6,7,2] [] [] t174873 = true := by
  decide +kernel
def t174872 : CertTree := (.conflictDup 1 4 7 10)
theorem t174872_ok : checkTreeNode 12 85 13 [1,4,12,8,10,0,3,11,6,7,2] [] [] t174872 = true := by
  decide +kernel
def t174871 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t174871_ok : checkTreeNode 12 85 13 [1,4,0,8,10,0,3,11,6,7,2] [12] [] t174871 = true := by
  decide +kernel
def t174870 : CertTree := (.conflictDup 6 8 8 11)
theorem t174870_ok : checkTreeNode 12 85 13 [1,4,0,8,10,11,3,12,6,7,2] [] [] t174870 = true := by
  decide +kernel
def t174869 : CertTree := (.conflictDup 1 4 4 7)
theorem t174869_ok : checkTreeNode 12 85 13 [1,4,12,8,10,11,3,0,6,7,2] [] [] t174869 = true := by
  decide +kernel
def t174868 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t174868_ok : checkTreeNode 12 85 13 [1,4,0,8,10,11,3,0,6,7,2] [12] [] t174868 = true := by
  decide +kernel
def t174867 : CertTree := (.conflictDup 6 8 8 10)
theorem t174867_ok : checkTreeNode 12 85 13 [1,4,0,8,0,7,3,12,6,9,2] [] [] t174867 = true := by
  decide +kernel
def t174866 : CertTree := (.branch false t195563 [(2,t195564),(7,t195565)])
theorem t174866_ok : checkTreeNode 12 85 13 [1,4,0,8,12,7,3,0,6,9,2] [] [] t174866 = true := by
  dsimp only [t174866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195563_ok,t195564_ok,t195565_ok]
  decide +kernel
def t174865 : CertTree := (.conflictDup 0 3 8 11)
theorem t174865_ok : checkTreeNode 12 85 13 [1,4,12,8,0,7,3,0,6,9,2] [] [] t174865 = true := by
  decide +kernel
def t174864 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t174864_ok : checkTreeNode 12 85 13 [1,4,0,8,0,7,3,0,6,9,2] [12] [] t174864 = true := by
  decide +kernel
def t174863 : CertTree := (.branch false t195560 [(2,t195561),(7,t195562)])
theorem t174863_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,3,0,6,8,2] [] [] t174863 = true := by
  dsimp only [t174863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195560_ok,t195561_ok,t195562_ok]
  decide +kernel
def t141153 : CertTree := (.branch false t174884 [(2,t174885),(3,t174886),(7,t174887)])
theorem t141153_ok : checkTreeNode 12 85 12 [1,4,0,0,10,8,3,0,6,7,2] [] [] t141153 = true := by
  dsimp only [t141153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174884_ok,t174885_ok,t174886_ok,t174887_ok]
  decide +kernel
def t141152 : CertTree := (.branch false t174880 [(2,t174881),(4,t174882),(7,t174883)])
theorem t141152_ok : checkTreeNode 12 85 12 [1,4,0,10,0,8,3,0,6,7,2] [] [] t141152 = true := by
  dsimp only [t141152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174880_ok,t174881_ok,t174882_ok,t174883_ok]
  decide +kernel
def t141151 : CertTree := (.branch false t174877 [(2,t174878),(5,t174879)])
theorem t141151_ok : checkTreeNode 12 85 12 [1,4,0,10,8,0,3,11,6,7,2] [] [] t141151 = true := by
  dsimp only [t141151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174877_ok,t174878_ok,t174879_ok]
  decide +kernel
def t141150 : CertTree := (.branch false t174874 [(2,t174875),(7,t174876)])
theorem t141150_ok : checkTreeNode 12 85 12 [1,4,0,10,8,11,3,0,6,7,2] [] [] t141150 = true := by
  dsimp only [t141150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174874_ok,t174875_ok,t174876_ok]
  decide +kernel
def t141149 : CertTree := (.conflictDup 1 3 8 11)
theorem t141149_ok : checkTreeNode 12 85 12 [1,4,11,10,8,0,3,0,6,7,2] [] [] t141149 = true := by
  decide +kernel
def t141148 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141148_ok : checkTreeNode 12 85 12 [1,4,0,10,8,0,3,0,6,7,2] [11] [] t141148 = true := by
  decide +kernel
def t141147 : CertTree := (.branch false t174871 [(2,t174872),(5,t174873)])
theorem t141147_ok : checkTreeNode 12 85 12 [1,4,0,8,10,0,3,11,6,7,2] [] [] t141147 = true := by
  dsimp only [t141147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174871_ok,t174872_ok,t174873_ok]
  decide +kernel
def t141146 : CertTree := (.branch false t174868 [(2,t174869),(7,t174870)])
theorem t141146_ok : checkTreeNode 12 85 12 [1,4,0,8,10,11,3,0,6,7,2] [] [] t141146 = true := by
  dsimp only [t141146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174868_ok,t174869_ok,t174870_ok]
  decide +kernel
def t141145 : CertTree := (.conflictDup 1 3 8 11)
theorem t141145_ok : checkTreeNode 12 85 12 [1,4,11,8,10,0,3,0,6,7,2] [] [] t141145 = true := by
  decide +kernel
def t141144 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141144_ok : checkTreeNode 12 85 12 [1,4,0,8,10,0,3,0,6,7,2] [11] [] t141144 = true := by
  decide +kernel
def t141143 : CertTree := (.conflictDup 3 5 8 10)
theorem t141143_ok : checkTreeNode 12 85 12 [1,4,0,9,8,7,3,0,6,11,2] [] [] t141143 = true := by
  decide +kernel
def t141142 : CertTree := (.conflictDup 3 5 7 9)
theorem t141142_ok : checkTreeNode 12 85 12 [1,4,0,9,8,7,3,11,6,0,2] [] [] t141142 = true := by
  decide +kernel
def t141141 : CertTree := (.conflictDup 1 3 4 6)
theorem t141141_ok : checkTreeNode 12 85 12 [1,4,11,9,8,7,3,0,6,0,2] [] [] t141141 = true := by
  decide +kernel
def t141140 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141140_ok : checkTreeNode 12 85 12 [1,4,0,9,8,7,3,0,6,0,2] [11] [] t141140 = true := by
  decide +kernel
def t141139 : CertTree := (.conflictDup 1 3 9 11)
theorem t141139_ok : checkTreeNode 12 85 12 [1,4,9,0,8,7,3,0,6,11,2] [] [] t141139 = true := by
  decide +kernel
def t141138 : CertTree := (.conflictDup 0 3 6 8)
theorem t141138_ok : checkTreeNode 12 85 12 [1,4,9,0,8,7,3,11,6,0,2] [] [] t141138 = true := by
  decide +kernel
def t141137 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c),(1,p 0x172d4926420e)] [])
theorem t141137_ok : checkTreeNode 12 85 12 [1,4,9,11,8,7,3,0,6,0,2] [] [] t141137 = true := by
  decide +kernel
def t141136 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t141136_ok : checkTreeNode 12 85 12 [1,4,9,0,8,7,3,0,6,0,2] [11] [] t141136 = true := by
  decide +kernel
def t141135 : CertTree := (.branch false t174864 [(2,t174865),(4,t174866),(7,t174867)])
theorem t141135_ok : checkTreeNode 12 85 12 [1,4,0,8,0,7,3,0,6,9,2] [] [] t141135 = true := by
  dsimp only [t141135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174864_ok,t174865_ok,t174866_ok,t174867_ok]
  decide +kernel
def t141134 : CertTree := (.conflictDup 4 7 8 11)
theorem t141134_ok : checkTreeNode 12 85 12 [1,4,0,8,9,7,3,0,6,11,2] [] [] t141134 = true := by
  decide +kernel
def t141133 : CertTree := (.conflictDup 3 5 7 9)
theorem t141133_ok : checkTreeNode 12 85 12 [1,4,0,8,9,7,3,11,6,0,2] [] [] t141133 = true := by
  decide +kernel
def t141132 : CertTree := (.conflictDup 2 4 4 7)
theorem t141132_ok : checkTreeNode 12 85 12 [1,4,11,8,9,7,3,0,6,0,2] [] [] t141132 = true := by
  decide +kernel
def t141131 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141131_ok : checkTreeNode 12 85 12 [1,4,0,8,9,7,3,0,6,0,2] [11] [] t141131 = true := by
  decide +kernel
def t141130 : CertTree := (.conflictDup 0 3 9 11)
theorem t141130_ok : checkTreeNode 12 85 12 [1,4,8,0,9,7,3,0,6,11,2] [] [] t141130 = true := by
  decide +kernel
def t141129 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t141129_ok : checkTreeNode 12 85 12 [1,4,8,0,9,7,3,11,6,0,2] [] [] t141129 = true := by
  decide +kernel
def t141128 : CertTree := (.conflictDup 2 4 4 7)
theorem t141128_ok : checkTreeNode 12 85 12 [1,4,8,11,9,7,3,0,6,0,2] [] [] t141128 = true := by
  decide +kernel
def t141127 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t141127_ok : checkTreeNode 12 85 12 [1,4,8,0,9,7,3,0,6,0,2] [11] [] t141127 = true := by
  decide +kernel
def t141126 : CertTree := (.conflictDup 6 8 8 10)
theorem t141126_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,11,6,8,2] [] [] t141126 = true := by
  decide +kernel
def t141125 : CertTree := (.advance 5 7 t174863)
theorem t141125_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,3,0,6,8,2] [] [] t141125 = true := by
  dsimp only [t141125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174863_ok]
  decide +kernel
def t141124 : CertTree := (.conflictDup 0 3 8 11)
theorem t141124_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,3,0,6,8,2] [] [] t141124 = true := by
  decide +kernel
def t141123 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t141123_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,0,6,8,2] [11] [] t141123 = true := by
  decide +kernel
def t102221 : CertTree := (.conflictDup 6 8 8 10)
theorem t102221_ok : checkTreeNode 12 85 11 [1,4,0,0,0,8,3,10,6,7,2] [] [] t102221 = true := by
  decide +kernel
def t102220 : CertTree := (.advance 5 7 t141153)
theorem t102220_ok : checkTreeNode 12 85 11 [1,4,0,0,10,8,3,0,6,7,2] [] [] t102220 = true := by
  dsimp only [t102220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141153_ok]
  decide +kernel
def t102219 : CertTree := (.advance 5 7 t141152)
theorem t102219_ok : checkTreeNode 12 85 11 [1,4,0,10,0,8,3,0,6,7,2] [] [] t102219 = true := by
  dsimp only [t102219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141152_ok]
  decide +kernel
def t102218 : CertTree := (.conflictDup 0 3 8 11)
theorem t102218_ok : checkTreeNode 12 85 11 [1,4,10,0,0,8,3,0,6,7,2] [] [] t102218 = true := by
  decide +kernel
def t102217 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t102217_ok : checkTreeNode 12 85 11 [1,4,0,0,0,8,3,0,6,7,2] [10] [] t102217 = true := by
  decide +kernel
def t102216 : CertTree := (.conflictDup 6 8 8 10)
theorem t102216_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,3,10,6,7,2] [] [] t102216 = true := by
  decide +kernel
def t102215 : CertTree := (.conflictDup 5 7 8 10)
theorem t102215_ok : checkTreeNode 12 85 11 [1,4,0,0,8,10,3,0,6,7,2] [] [] t102215 = true := by
  decide +kernel
def t102214 : CertTree := (.branch false t141148 [(2,t141149),(5,t141150),(7,t141151)])
theorem t102214_ok : checkTreeNode 12 85 11 [1,4,0,10,8,0,3,0,6,7,2] [] [] t102214 = true := by
  dsimp only [t102214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141148_ok,t141149_ok,t141150_ok,t141151_ok]
  decide +kernel
def t102213 : CertTree := (.conflictDup 0 3 8 11)
theorem t102213_ok : checkTreeNode 12 85 11 [1,4,10,0,8,0,3,0,6,7,2] [] [] t102213 = true := by
  decide +kernel
def t102212 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102212_ok : checkTreeNode 12 85 11 [1,4,0,0,8,0,3,0,6,7,2] [10] [] t102212 = true := by
  decide +kernel
def t102211 : CertTree := (.conflictDup 6 8 8 10)
theorem t102211_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,3,10,6,7,2] [] [] t102211 = true := by
  decide +kernel
def t102210 : CertTree := (.conflictDup 5 7 8 10)
theorem t102210_ok : checkTreeNode 12 85 11 [1,4,0,8,0,10,3,0,6,7,2] [] [] t102210 = true := by
  decide +kernel
def t102209 : CertTree := (.branch false t141144 [(2,t141145),(5,t141146),(7,t141147)])
theorem t102209_ok : checkTreeNode 12 85 11 [1,4,0,8,10,0,3,0,6,7,2] [] [] t102209 = true := by
  dsimp only [t102209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141144_ok,t141145_ok,t141146_ok,t141147_ok]
  decide +kernel
def t102208 : CertTree := (.conflictDup 0 3 8 11)
theorem t102208_ok : checkTreeNode 12 85 11 [1,4,10,8,0,0,3,0,6,7,2] [] [] t102208 = true := by
  decide +kernel
def t102207 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102207_ok : checkTreeNode 12 85 11 [1,4,0,8,0,0,3,0,6,7,2] [10] [] t102207 = true := by
  decide +kernel
def t102206 : CertTree := (.branch false t141140 [(2,t141141),(7,t141142),(9,t141143)])
theorem t102206_ok : checkTreeNode 12 85 11 [1,4,0,9,8,7,3,0,6,0,2] [] [] t102206 = true := by
  dsimp only [t102206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141140_ok,t141141_ok,t141142_ok,t141143_ok]
  decide +kernel
def t102205 : CertTree := (.branch false t141136 [(3,t141137),(7,t141138),(9,t141139)])
theorem t102205_ok : checkTreeNode 12 85 11 [1,4,9,0,8,7,3,0,6,0,2] [] [] t102205 = true := by
  dsimp only [t102205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141136_ok,t141137_ok,t141138_ok,t141139_ok]
  decide +kernel
def t102204 : CertTree := (.advance 9 11 t141135)
theorem t102204_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,3,0,6,9,2] [] [] t102204 = true := by
  dsimp only [t102204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141135_ok]
  decide +kernel
def t102203 : CertTree := (.branch false t141131 [(2,t141132),(7,t141133),(9,t141134)])
theorem t102203_ok : checkTreeNode 12 85 11 [1,4,0,8,9,7,3,0,6,0,2] [] [] t102203 = true := by
  dsimp only [t102203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141131_ok,t141132_ok,t141133_ok,t141134_ok]
  decide +kernel
def t102202 : CertTree := (.branch false t141127 [(3,t141128),(7,t141129),(9,t141130)])
theorem t102202_ok : checkTreeNode 12 85 11 [1,4,8,0,9,7,3,0,6,0,2] [] [] t102202 = true := by
  dsimp only [t102202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141127_ok,t141128_ok,t141129_ok,t141130_ok]
  decide +kernel
def t102201 : CertTree := (.conflictDup 4 7 8 11)
theorem t102201_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,3,0,6,10,2] [] [] t102201 = true := by
  decide +kernel
def t102200 : CertTree := (.conflictDup 3 5 7 9)
theorem t102200_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,3,10,6,0,2] [] [] t102200 = true := by
  decide +kernel
def t102199 : CertTree := (.conflictDup 0 3 4 6)
theorem t102199_ok : checkTreeNode 12 85 11 [1,4,10,9,7,8,3,0,6,0,2] [] [] t102199 = true := by
  decide +kernel
def t102198 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102198_ok : checkTreeNode 12 85 11 [1,4,0,9,7,8,3,0,6,0,2] [10] [] t102198 = true := by
  decide +kernel
def t102197 : CertTree := (.conflictDup 4 7 8 11)
theorem t102197_ok : checkTreeNode 12 85 11 [1,4,9,0,7,8,3,0,6,10,2] [] [] t102197 = true := by
  decide +kernel
def t102196 : CertTree := (.conflictDup 1 3 6 8)
theorem t102196_ok : checkTreeNode 12 85 11 [1,4,9,0,7,8,3,10,6,0,2] [] [] t102196 = true := by
  decide +kernel
def t102195 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t102195_ok : checkTreeNode 12 85 11 [1,4,9,10,7,8,3,0,6,0,2] [] [] t102195 = true := by
  decide +kernel
def t102194 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t102194_ok : checkTreeNode 12 85 11 [1,4,9,0,7,8,3,0,6,0,2] [10] [] t102194 = true := by
  decide +kernel
def t102193 : CertTree := (.conflictDup 5 7 9 11)
theorem t102193_ok : checkTreeNode 12 85 11 [1,4,0,8,7,9,3,0,6,10,2] [] [] t102193 = true := by
  decide +kernel
def t102192 : CertTree := (.conflictDup 4 6 7 9)
theorem t102192_ok : checkTreeNode 12 85 11 [1,4,0,8,7,9,3,10,6,0,2] [] [] t102192 = true := by
  decide +kernel
def t102191 : CertTree := (.conflictDup 0 3 3 5)
theorem t102191_ok : checkTreeNode 12 85 11 [1,4,10,8,7,9,3,0,6,0,2] [] [] t102191 = true := by
  decide +kernel
def t102190 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102190_ok : checkTreeNode 12 85 11 [1,4,0,8,7,9,3,0,6,0,2] [10] [] t102190 = true := by
  decide +kernel
def t102189 : CertTree := (.conflictDup 0 3 6 8)
theorem t102189_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,3,10,6,9,2] [] [] t102189 = true := by
  decide +kernel
def t102188 : CertTree := (.conflictDup 4 6 8 11)
theorem t102188_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,3,0,6,9,2] [] [] t102188 = true := by
  decide +kernel
def t102187 : CertTree := (.conflictDup 3 5 8 11)
theorem t102187_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,3,0,6,9,2] [] [] t102187 = true := by
  decide +kernel
def t102186 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t102186_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,3,0,6,9,2] [10] [] t102186 = true := by
  decide +kernel
def t102185 : CertTree := (.branch false t141123 [(2,t141124),(4,t141125),(7,t141126)])
theorem t102185_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,0,6,8,2] [] [] t102185 = true := by
  dsimp only [t102185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141123_ok,t141124_ok,t141125_ok,t141126_ok]
  decide +kernel
def t102184 : CertTree := (.conflictDup 3 5 8 10)
theorem t102184_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,3,0,6,10,2] [] [] t102184 = true := by
  decide +kernel
def t102183 : CertTree := (.conflictDup 3 5 7 9)
theorem t102183_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,3,10,6,0,2] [] [] t102183 = true := by
  decide +kernel
def t102182 : CertTree := (.conflictDup 2 4 4 6)
theorem t102182_ok : checkTreeNode 12 85 11 [1,4,10,7,9,8,3,0,6,0,2] [] [] t102182 = true := by
  decide +kernel
def t102181 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102181_ok : checkTreeNode 12 85 11 [1,4,0,7,9,8,3,0,6,0,2] [10] [] t102181 = true := by
  decide +kernel
def t102180 : CertTree := (.conflictDup 5 7 9 11)
theorem t102180_ok : checkTreeNode 12 85 11 [1,4,0,7,8,9,3,0,6,10,2] [] [] t102180 = true := by
  decide +kernel
def t102179 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t102179_ok : checkTreeNode 12 85 11 [1,4,0,7,8,9,3,10,6,0,2] [] [] t102179 = true := by
  decide +kernel
def t102178 : CertTree := (.conflictDup 2 4 4 6)
theorem t102178_ok : checkTreeNode 12 85 11 [1,4,10,7,8,9,3,0,6,0,2] [] [] t102178 = true := by
  decide +kernel
def t102177 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102177_ok : checkTreeNode 12 85 11 [1,4,0,7,8,9,3,0,6,0,2] [10] [] t102177 = true := by
  decide +kernel
def t65142 : CertTree := (.conflictDup 0 3 9 11)
theorem t65142_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,3,0,9,2] [] [] t65142 = true := by
  decide +kernel
def t65141 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(1429,p 0x16a50839c2108),(1428,p 0x16a50739c2108)] [])
theorem t65141_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,3,9,0,2] [] [] t65141 = true := by
  decide +kernel
def t65140 : CertTree := (.dual 9998 [(714,p 0x5d72d2812938949868c41852082902),(2143,p 0x174c94a02108),(714,p 0xb5282108)] [])
theorem t65140_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,9,3,0,0,2] [] [] t65140 = true := by
  decide +kernel
def t65139 : CertTree := (.conflictDup 2 4 4 6)
theorem t65139_ok : checkTreeNode 12 85 10 [1,4,6,9,8,7,0,3,0,0,2] [] [] t65139 = true := by
  decide +kernel
def t65138 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65138_ok : checkTreeNode 12 85 10 [1,4,6,0,8,7,0,3,0,0,2] [9] [] t65138 = true := by
  decide +kernel
def t65137 : CertTree := (.conflictDup 0 3 9 11)
theorem t65137_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,3,0,9,2] [] [] t65137 = true := by
  decide +kernel
def t65136 : CertTree := (.dual 9998 [(714,p 0xb96a48b520992730839468c41852082902),(1429,p 0x16a50839c2108),(1428,p 0x16a50739c2108)] [])
theorem t65136_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,3,9,0,2] [] [] t65136 = true := by
  decide +kernel
def t65135 : CertTree := (.dual 9998 [(714,p 0x5d72d2812938949868c41852082902),(2143,p 0x174c94a02108),(714,p 0xb5282108)] [])
theorem t65135_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,9,3,0,0,2] [] [] t65135 = true := by
  decide +kernel
def t65134 : CertTree := (.conflictDup 2 4 4 6)
theorem t65134_ok : checkTreeNode 12 85 10 [1,4,6,9,7,8,0,3,0,0,2] [] [] t65134 = true := by
  decide +kernel
def t65133 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65133_ok : checkTreeNode 12 85 10 [1,4,6,0,7,8,0,3,0,0,2] [9] [] t65133 = true := by
  decide +kernel
def t64212 : CertTree := (.branch false t102217 [(2,t102218),(3,t102219),(4,t102220),(7,t102221)])
theorem t64212_ok : checkTreeNode 12 85 10 [1,4,0,0,0,8,3,0,6,7,2] [] [] t64212 = true := by
  dsimp only [t64212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102217_ok,t102218_ok,t102219_ok,t102220_ok,t102221_ok]
  decide +kernel
def t64211 : CertTree := (.branch false t102212 [(2,t102213),(3,t102214),(5,t102215),(7,t102216)])
theorem t64211_ok : checkTreeNode 12 85 10 [1,4,0,0,8,0,3,0,6,7,2] [] [] t64211 = true := by
  dsimp only [t64211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102212_ok,t102213_ok,t102214_ok,t102215_ok,t102216_ok]
  decide +kernel
def t64210 : CertTree := (.branch false t102207 [(2,t102208),(4,t102209),(5,t102210),(7,t102211)])
theorem t64210_ok : checkTreeNode 12 85 10 [1,4,0,8,0,0,3,0,6,7,2] [] [] t64210 = true := by
  dsimp only [t64210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102207_ok,t102208_ok,t102209_ok,t102210_ok,t102211_ok]
  decide +kernel
def t64209 : CertTree := (.conflictDup 4 6 8 10)
theorem t64209_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,3,0,6,9,2] [] [] t64209 = true := by
  decide +kernel
def t64208 : CertTree := (.conflictDup 4 6 7 9)
theorem t64208_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,3,9,6,0,2] [] [] t64208 = true := by
  decide +kernel
def t64207 : CertTree := (.advance 5 7 t102206)
theorem t64207_ok : checkTreeNode 12 85 10 [1,4,0,9,8,7,3,0,6,0,2] [] [] t64207 = true := by
  dsimp only [t64207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102206_ok]
  decide +kernel
def t64206 : CertTree := (.advance 5 7 t102205)
theorem t64206_ok : checkTreeNode 12 85 10 [1,4,9,0,8,7,3,0,6,0,2] [] [] t64206 = true := by
  dsimp only [t64206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102205_ok]
  decide +kernel
def t64205 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64205_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,3,0,6,0,2] [9] [] t64205 = true := by
  decide +kernel
def t64204 : CertTree := (.advance 5 7 t102204)
theorem t64204_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,3,0,6,9,2] [] [] t64204 = true := by
  dsimp only [t64204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102204_ok]
  decide +kernel
def t64203 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64203_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,3,9,6,0,2] [] [] t64203 = true := by
  decide +kernel
def t64202 : CertTree := (.advance 5 7 t102203)
theorem t64202_ok : checkTreeNode 12 85 10 [1,4,0,8,9,7,3,0,6,0,2] [] [] t64202 = true := by
  dsimp only [t64202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102203_ok]
  decide +kernel
def t64201 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64201_ok : checkTreeNode 12 85 10 [1,4,9,8,0,7,3,0,6,0,2] [] [] t64201 = true := by
  decide +kernel
def t64200 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64200_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,3,0,6,0,2] [9] [] t64200 = true := by
  decide +kernel
def t64199 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t64199_ok : checkTreeNode 12 85 10 [1,4,8,0,0,7,3,0,6,9,2] [] [] t64199 = true := by
  decide +kernel
def t64198 : CertTree := (.conflictDup 1 3 6 8)
theorem t64198_ok : checkTreeNode 12 85 10 [1,4,8,0,0,7,3,9,6,0,2] [] [] t64198 = true := by
  decide +kernel
def t64197 : CertTree := (.advance 5 7 t102202)
theorem t64197_ok : checkTreeNode 12 85 10 [1,4,8,0,9,7,3,0,6,0,2] [] [] t64197 = true := by
  dsimp only [t64197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102202_ok]
  decide +kernel
def t64196 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t64196_ok : checkTreeNode 12 85 10 [1,4,8,9,0,7,3,0,6,0,2] [] [] t64196 = true := by
  decide +kernel
def t64195 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t64195_ok : checkTreeNode 12 85 10 [1,4,8,0,0,7,3,0,6,0,2] [9] [] t64195 = true := by
  decide +kernel
def t64194 : CertTree := (.dual 6 [(1,p 0x88e628d24418820c2)] [])
theorem t64194_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,9,6,8,2] [] [] t64194 = true := by
  decide +kernel
def t64193 : CertTree := (.conflictDup 4 6 8 11)
theorem t64193_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,3,0,6,8,2] [] [] t64193 = true := by
  decide +kernel
def t64192 : CertTree := (.conflictDup 3 5 8 11)
theorem t64192_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,3,0,6,8,2] [] [] t64192 = true := by
  decide +kernel
def t64191 : CertTree := (.conflictDup 0 3 8 10)
theorem t64191_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,3,0,6,8,2] [] [] t64191 = true := by
  decide +kernel
def t64190 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64190_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,0,6,8,2] [9] [] t64190 = true := by
  decide +kernel
def t64189 : CertTree := (.conflictDup 5 7 9 11)
theorem t64189_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,3,0,6,9,2] [] [] t64189 = true := by
  decide +kernel
def t64188 : CertTree := (.conflictDup 4 6 7 9)
theorem t64188_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,3,9,6,0,2] [] [] t64188 = true := by
  decide +kernel
def t64187 : CertTree := (.branch false t102198 [(2,t102199),(7,t102200),(9,t102201)])
theorem t64187_ok : checkTreeNode 12 85 10 [1,4,0,9,7,8,3,0,6,0,2] [] [] t64187 = true := by
  dsimp only [t64187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102198_ok,t102199_ok,t102200_ok,t102201_ok]
  decide +kernel
def t64186 : CertTree := (.branch false t102194 [(3,t102195),(7,t102196),(9,t102197)])
theorem t64186_ok : checkTreeNode 12 85 10 [1,4,9,0,7,8,3,0,6,0,2] [] [] t64186 = true := by
  dsimp only [t64186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102194_ok,t102195_ok,t102196_ok,t102197_ok]
  decide +kernel
def t64185 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64185_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,3,0,6,0,2] [9] [] t64185 = true := by
  decide +kernel
def t64184 : CertTree := (.conflictDup 3 5 8 10)
theorem t64184_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,3,0,6,9,2] [] [] t64184 = true := by
  decide +kernel
def t64183 : CertTree := (.conflictDup 3 5 7 9)
theorem t64183_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,3,9,6,0,2] [] [] t64183 = true := by
  decide +kernel
def t64182 : CertTree := (.branch false t102190 [(2,t102191),(7,t102192),(9,t102193)])
theorem t64182_ok : checkTreeNode 12 85 10 [1,4,0,8,7,9,3,0,6,0,2] [] [] t64182 = true := by
  dsimp only [t64182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102190_ok,t102191_ok,t102192_ok,t102193_ok]
  decide +kernel
def t64181 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64181_ok : checkTreeNode 12 85 10 [1,4,9,8,7,0,3,0,6,0,2] [] [] t64181 = true := by
  decide +kernel
def t64180 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64180_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,3,0,6,0,2] [9] [] t64180 = true := by
  decide +kernel
def t64179 : CertTree := (.branch false t102186 [(3,t102187),(5,t102188),(7,t102189)])
theorem t64179_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,3,0,6,9,2] [] [] t64179 = true := by
  dsimp only [t64179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102186_ok,t102187_ok,t102188_ok,t102189_ok]
  decide +kernel
def t64178 : CertTree := (.conflictDup 1 3 6 8)
theorem t64178_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,3,9,6,0,2] [] [] t64178 = true := by
  decide +kernel
def t64177 : CertTree := (.conflictDup 1 3 5 7)
theorem t64177_ok : checkTreeNode 12 85 10 [1,4,8,0,7,9,3,0,6,0,2] [] [] t64177 = true := by
  decide +kernel
def t64176 : CertTree := (.dual 10002 [(217,p 0x172d492e4a0e4473143988),(870,p 0x172d492e4a0e4473143188),(217,p 0x172d49264a0e4473143188),(653,p 0xb96a49121071e318a)] [])
theorem t64176_ok : checkTreeNode 12 85 10 [1,4,8,9,7,0,3,0,6,0,2] [] [] t64176 = true := by
  decide +kernel
def t64175 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64175_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,3,0,6,0,2] [9] [] t64175 = true := by
  decide +kernel
def t64174 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2),(476,p 0x294a)] [])
theorem t64174_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,9,6,8,2] [] [] t64174 = true := by
  decide +kernel
def t64173 : CertTree := (.advance 9 11 t102185)
theorem t64173_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,3,0,6,8,2] [] [] t64173 = true := by
  dsimp only [t64173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102185_ok]
  decide +kernel
def t64172 : CertTree := (.conflictDup 3 5 8 11)
theorem t64172_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,3,0,6,8,2] [] [] t64172 = true := by
  decide +kernel
def t64171 : CertTree := (.conflictDup 2 4 8 11)
theorem t64171_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,3,0,6,8,2] [] [] t64171 = true := by
  decide +kernel
def t64170 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64170_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,0,6,8,2] [9] [] t64170 = true := by
  decide +kernel
def t64169 : CertTree := (.conflictDup 5 7 9 11)
theorem t64169_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,3,0,6,9,2] [] [] t64169 = true := by
  decide +kernel
def t64168 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t64168_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,3,9,6,0,2] [] [] t64168 = true := by
  decide +kernel
def t64167 : CertTree := (.branch false t102181 [(2,t102182),(7,t102183),(9,t102184)])
theorem t64167_ok : checkTreeNode 12 85 10 [1,4,0,7,9,8,3,0,6,0,2] [] [] t64167 = true := by
  dsimp only [t64167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102181_ok,t102182_ok,t102183_ok,t102184_ok]
  decide +kernel
def t64166 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e3148),(1,p 0xb96a49321071a2948)] [])
theorem t64166_ok : checkTreeNode 12 85 10 [1,4,9,7,0,8,3,0,6,0,2] [] [] t64166 = true := by
  decide +kernel
def t64165 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64165_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,3,0,6,0,2] [9] [] t64165 = true := by
  decide +kernel
def t64164 : CertTree := (.conflictDup 3 5 8 10)
theorem t64164_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,3,0,6,9,2] [] [] t64164 = true := by
  decide +kernel
def t64163 : CertTree := (.conflictDup 3 5 7 9)
theorem t64163_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,3,9,6,0,2] [] [] t64163 = true := by
  decide +kernel
def t64162 : CertTree := (.branch false t102177 [(2,t102178),(7,t102179),(9,t102180)])
theorem t64162_ok : checkTreeNode 12 85 10 [1,4,0,7,8,9,3,0,6,0,2] [] [] t64162 = true := by
  dsimp only [t64162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102177_ok,t102178_ok,t102179_ok,t102180_ok]
  decide +kernel
def t64161 : CertTree := (.dual 9998 [(161,p 0x2e5a925c941c88e62873103186),(968,p 0x172d492e4a0e4473143188),(161,p 0x172d49264a0e4473143188),(645,p 0xb96a49121071e318a)] [])
theorem t64161_ok : checkTreeNode 12 85 10 [1,4,9,7,8,0,3,0,6,0,2] [] [] t64161 = true := by
  decide +kernel
def t64160 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64160_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,3,0,6,0,2] [9] [] t64160 = true := by
  decide +kernel
def t64159 : CertTree := (.conflictDup 1 3 9 11)
theorem t64159_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,3,0,6,9,2] [] [] t64159 = true := by
  decide +kernel
def t64158 : CertTree := (.conflictDup 0 3 6 8)
theorem t64158_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,3,9,6,0,2] [] [] t64158 = true := by
  decide +kernel
def t64157 : CertTree := (.conflictDup 0 3 5 7)
theorem t64157_ok : checkTreeNode 12 85 10 [1,4,7,0,8,9,3,0,6,0,2] [] [] t64157 = true := by
  decide +kernel
def t64156 : CertTree := (.dual 9998 [(161,p 0x2e5a925c941c88e62873103186),(968,p 0x172d492e4a0e4473143188),(161,p 0x172d49264a0e4473143188),(645,p 0xb96a49121071e318a)] [])
theorem t64156_ok : checkTreeNode 12 85 10 [1,4,7,9,8,0,3,0,6,0,2] [] [] t64156 = true := by
  decide +kernel
def t64155 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64155_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,3,0,6,0,2] [9] [] t64155 = true := by
  decide +kernel
def t34901 : CertTree := (.conflictDup 1 3 9 11)
theorem t34901_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,3,0,8,2] [] [] t34901 = true := by
  decide +kernel
def t34900 : CertTree := (.conflictDup 0 3 7 9)
theorem t34900_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,3,8,0,2] [] [] t34900 = true := by
  decide +kernel
def t34899 : CertTree := (.conflictDup 0 3 6 8)
theorem t34899_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,8,3,0,0,2] [] [] t34899 = true := by
  decide +kernel
def t34898 : CertTree := (.branch false t65138 [(3,t65139),(6,t65140),(8,t65141),(9,t65142)])
theorem t34898_ok : checkTreeNode 12 85 9 [1,4,6,0,8,7,0,3,0,0,2] [] [] t34898 = true := by
  dsimp only [t34898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65138_ok,t65139_ok,t65140_ok,t65141_ok,t65142_ok]
  decide +kernel
def t34897 : CertTree := (.dual 16 [(1,p 0x5d72d282241cc3462903146),(1,p 0x2eb92941120e61a3148),(1,p 0x2eb92941120e61a2948),(1,p 0x2e992941120e61a2948)] [])
theorem t34897_ok : checkTreeNode 12 85 9 [1,4,6,8,0,7,0,3,0,0,2] [] [] t34897 = true := by
  decide +kernel
def t34896 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t34896_ok : checkTreeNode 12 85 9 [1,4,6,0,0,7,0,3,0,0,2] [8] [] t34896 = true := by
  decide +kernel
def t34895 : CertTree := (.conflictDup 1 3 9 11)
theorem t34895_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,3,0,8,2] [] [] t34895 = true := by
  decide +kernel
def t34894 : CertTree := (.conflictDup 0 3 7 9)
theorem t34894_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,3,8,0,2] [] [] t34894 = true := by
  decide +kernel
def t34893 : CertTree := (.conflictDup 0 3 6 8)
theorem t34893_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,8,3,0,0,2] [] [] t34893 = true := by
  decide +kernel
def t34892 : CertTree := (.branch false t65133 [(3,t65134),(6,t65135),(8,t65136),(9,t65137)])
theorem t34892_ok : checkTreeNode 12 85 9 [1,4,6,0,7,8,0,3,0,0,2] [] [] t34892 = true := by
  dsimp only [t34892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65133_ok,t65134_ok,t65135_ok,t65136_ok,t65137_ok]
  decide +kernel
def t34891 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t34891_ok : checkTreeNode 12 85 9 [1,4,6,8,7,0,0,3,0,0,2] [] [] t34891 = true := by
  decide +kernel
def t34890 : CertTree := (.dual 48 [(2,p 0x2eb9694174c831478c41852082902),(1,p 0x2eb96941344731468a41842082102),(2,p 0x2eb96941144731468841842082102),(3,p 0xb9694913c63142908),(1,p 0x5a943c63182108)] [])
theorem t34890_ok : checkTreeNode 12 85 9 [1,4,6,0,7,0,0,3,0,0,2] [8] [] t34890 = true := by
  decide +kernel
def t34320 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t34320_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,3,8,6,7,2] [] [] t34320 = true := by
  decide +kernel
def t34319 : CertTree := (.advance 9 11 t64212)
theorem t34319_ok : checkTreeNode 12 85 9 [1,4,0,0,0,8,3,0,6,7,2] [] [] t34319 = true := by
  dsimp only [t34319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64212_ok]
  decide +kernel
def t34318 : CertTree := (.advance 9 11 t64211)
theorem t34318_ok : checkTreeNode 12 85 9 [1,4,0,0,8,0,3,0,6,7,2] [] [] t34318 = true := by
  dsimp only [t34318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64211_ok]
  decide +kernel
def t34317 : CertTree := (.advance 9 11 t64210)
theorem t34317_ok : checkTreeNode 12 85 9 [1,4,0,8,0,0,3,0,6,7,2] [] [] t34317 = true := by
  dsimp only [t34317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64210_ok]
  decide +kernel
def t34316 : CertTree := (.conflictDup 0 3 8 10)
theorem t34316_ok : checkTreeNode 12 85 9 [1,4,8,0,0,0,3,0,6,7,2] [] [] t34316 = true := by
  decide +kernel
def t34315 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t34315_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,3,0,6,7,2] [8] [] t34315 = true := by
  decide +kernel
def t34314 : CertTree := (.conflictDup 5 7 9 11)
theorem t34314_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,0,6,8,2] [] [] t34314 = true := by
  decide +kernel
def t34313 : CertTree := (.dual 6 [(1,p 0x5cb5245a9044d24418820c2)] [])
theorem t34313_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,8,6,0,2] [] [] t34313 = true := by
  decide +kernel
def t34312 : CertTree := (.branch false t64205 [(2,t64206),(3,t64207),(7,t64208),(9,t64209)])
theorem t34312_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,3,0,6,0,2] [] [] t34312 = true := by
  dsimp only [t34312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64205_ok,t64206_ok,t64207_ok,t64208_ok,t64209_ok]
  decide +kernel
def t34311 : CertTree := (.branch false t64200 [(2,t64201),(4,t64202),(7,t64203),(9,t64204)])
theorem t34311_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,3,0,6,0,2] [] [] t34311 = true := by
  dsimp only [t34311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64200_ok,t64201_ok,t64202_ok,t64203_ok,t64204_ok]
  decide +kernel
def t34310 : CertTree := (.branch false t64195 [(3,t64196),(4,t64197),(7,t64198),(9,t64199)])
theorem t34310_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,3,0,6,0,2] [] [] t34310 = true := by
  dsimp only [t34310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64195_ok,t64196_ok,t64197_ok,t64198_ok,t64199_ok]
  decide +kernel
def t34309 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t34309_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,0,6,0,2] [8] [] t34309 = true := by
  decide +kernel
def t34308 : CertTree := (.branch false t64190 [(2,t64191),(3,t64192),(5,t64193),(7,t64194)])
theorem t34308_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,0,6,8,2] [] [] t34308 = true := by
  dsimp only [t34308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64190_ok,t64191_ok,t64192_ok,t64193_ok,t64194_ok]
  decide +kernel
def t34307 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t34307_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,8,6,0,2] [] [] t34307 = true := by
  decide +kernel
def t34306 : CertTree := (.branch false t64185 [(2,t64186),(3,t64187),(7,t64188),(9,t64189)])
theorem t34306_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,3,0,6,0,2] [] [] t34306 = true := by
  dsimp only [t34306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64185_ok,t64186_ok,t64187_ok,t64188_ok,t64189_ok]
  decide +kernel
def t34305 : CertTree := (.branch false t64180 [(2,t64181),(5,t64182),(7,t64183),(9,t64184)])
theorem t34305_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,3,0,6,0,2] [] [] t34305 = true := by
  dsimp only [t34305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64180_ok,t64181_ok,t64182_ok,t64183_ok,t64184_ok]
  decide +kernel
def t34304 : CertTree := (.branch false t64175 [(3,t64176),(5,t64177),(7,t64178),(9,t64179)])
theorem t34304_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,3,0,6,0,2] [] [] t34304 = true := by
  dsimp only [t34304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64175_ok,t64176_ok,t64177_ok,t64178_ok,t64179_ok]
  decide +kernel
def t34303 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t34303_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,0,6,0,2] [8] [] t34303 = true := by
  decide +kernel
def t34302 : CertTree := (.branch false t64170 [(2,t64171),(4,t64172),(5,t64173),(7,t64174)])
theorem t34302_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,0,6,8,2] [] [] t34302 = true := by
  dsimp only [t34302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64170_ok,t64171_ok,t64172_ok,t64173_ok,t64174_ok]
  decide +kernel
def t34301 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t34301_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,8,6,0,2] [] [] t34301 = true := by
  decide +kernel
def t34300 : CertTree := (.branch false t64165 [(2,t64166),(4,t64167),(7,t64168),(9,t64169)])
theorem t34300_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,3,0,6,0,2] [] [] t34300 = true := by
  dsimp only [t34300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64165_ok,t64166_ok,t64167_ok,t64168_ok,t64169_ok]
  decide +kernel
def t34299 : CertTree := (.branch false t64160 [(2,t64161),(5,t64162),(7,t64163),(9,t64164)])
theorem t34299_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,3,0,6,0,2] [] [] t34299 = true := by
  dsimp only [t34299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64160_ok,t64161_ok,t64162_ok,t64163_ok,t64164_ok]
  decide +kernel
def t34298 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34298_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,3,0,6,0,2] [] [] t34298 = true := by
  decide +kernel
def t34297 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t34297_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,0,6,0,2] [8] [] t34297 = true := by
  decide +kernel
def t34296 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t34296_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,3,0,6,8,2] [] [] t34296 = true := by
  decide +kernel
def t34295 : CertTree := (.conflictDup 1 3 6 8)
theorem t34295_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,3,8,6,0,2] [] [] t34295 = true := by
  decide +kernel
def t34294 : CertTree := (.conflictDup 1 3 5 7)
theorem t34294_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,3,0,6,0,2] [] [] t34294 = true := by
  decide +kernel
def t34293 : CertTree := (.branch false t64155 [(3,t64156),(5,t64157),(7,t64158),(9,t64159)])
theorem t34293_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,3,0,6,0,2] [] [] t34293 = true := by
  dsimp only [t34293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64155_ok,t64156_ok,t64157_ok,t64158_ok,t64159_ok]
  decide +kernel
def t34292 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34292_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,3,0,6,0,2] [] [] t34292 = true := by
  decide +kernel
def t34291 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t34291_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,3,0,6,0,2] [8] [] t34291 = true := by
  decide +kernel
def t17662 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t17662_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,3,0,7,2] [] [] t17662 = true := by
  decide +kernel
def t17661 : CertTree := (.conflictDup 1 3 7 9)
theorem t17661_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,3,7,0,2] [] [] t17661 = true := by
  decide +kernel
def t17660 : CertTree := (.conflictDup 1 3 6 8)
theorem t17660_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,7,3,0,0,2] [] [] t17660 = true := by
  decide +kernel
def t17659 : CertTree := (.branch false t34896 [(3,t34897),(4,t34898),(6,t34899),(8,t34900),(9,t34901)])
theorem t17659_ok : checkTreeNode 12 85 8 [1,4,6,0,0,7,0,3,0,0,2] [] [] t17659 = true := by
  dsimp only [t17659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34896_ok,t34897_ok,t34898_ok,t34899_ok,t34900_ok,t34901_ok]
  decide +kernel
def t17658 : CertTree := (.branch false t34890 [(3,t34891),(5,t34892),(6,t34893),(8,t34894),(9,t34895)])
theorem t17658_ok : checkTreeNode 12 85 8 [1,4,6,0,7,0,0,3,0,0,2] [] [] t17658 = true := by
  dsimp only [t17658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34890_ok,t34891_ok,t34892_ok,t34893_ok,t34894_ok,t34895_ok]
  decide +kernel
def t17657 : CertTree := (.dual 10000 [(833,p 0xbae5a504d13c62902946),(417,p 0xbae4a504513452902946),(417,p 0x5d725282279a2948),(416,p 0x1725292279a2948),(417,p 0x172529226962948)] [])
theorem t17657_ok : checkTreeNode 12 85 8 [1,4,6,7,0,0,0,3,0,0,2] [] [] t17657 = true := by
  decide +kernel
def t17656 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a278c41852082902),(1,p 0x5d72d282689e68a41842082102),(2,p 0x5d72d282289e68841842082102),(3,p 0x172d292279a2908),(1,p 0x2d4a1e6962108)] [])
theorem t17656_ok : checkTreeNode 12 85 8 [1,4,6,0,0,0,0,3,0,0,2] [7] [] t17656 = true := by
  decide +kernel
def t17283 : CertTree := (.branch false t34315 [(2,t34316),(3,t34317),(4,t34318),(5,t34319),(7,t34320)])
theorem t17283_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,0,6,7,2] [] [] t17283 = true := by
  dsimp only [t17283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34315_ok,t34316_ok,t34317_ok,t34318_ok,t34319_ok,t34320_ok]
  decide +kernel
def t17282 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t17282_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,7,6,0,2] [] [] t17282 = true := by
  decide +kernel
def t17281 : CertTree := (.branch false t34309 [(2,t34310),(3,t34311),(4,t34312),(7,t34313),(9,t34314)])
theorem t17281_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,3,0,6,0,2] [] [] t17281 = true := by
  dsimp only [t17281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34309_ok,t34310_ok,t34311_ok,t34312_ok,t34313_ok,t34314_ok]
  decide +kernel
def t17280 : CertTree := (.branch false t34303 [(2,t34304),(3,t34305),(5,t34306),(7,t34307),(9,t34308)])
theorem t17280_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,3,0,6,0,2] [] [] t17280 = true := by
  dsimp only [t17280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34303_ok,t34304_ok,t34305_ok,t34306_ok,t34307_ok,t34308_ok]
  decide +kernel
def t17279 : CertTree := (.branch false t34297 [(2,t34298),(4,t34299),(5,t34300),(7,t34301),(9,t34302)])
theorem t17279_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,3,0,6,0,2] [] [] t17279 = true := by
  dsimp only [t17279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34297_ok,t34298_ok,t34299_ok,t34300_ok,t34301_ok,t34302_ok]
  decide +kernel
def t17278 : CertTree := (.branch false t34291 [(3,t34292),(4,t34293),(5,t34294),(7,t34295),(9,t34296)])
theorem t17278_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,3,0,6,0,2] [] [] t17278 = true := by
  dsimp only [t17278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34291_ok,t34292_ok,t34293_ok,t34294_ok,t34295_ok,t34296_ok]
  decide +kernel
def t17277 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t17277_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,0,6,0,2] [7] [] t17277 = true := by
  decide +kernel
def t8238 : CertTree := (.branch false t17656 [(3,t17657),(4,t17658),(5,t17659),(6,t17660),(8,t17661),(9,t17662)])
theorem t8238_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,0,3,0,0,2] [] [] t8238 = true := by
  dsimp only [t8238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17656_ok,t17657_ok,t17658_ok,t17659_ok,t17660_ok,t17661_ok,t17662_ok]
  decide +kernel
def t8237 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t8237_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,3,0,0,2] [6] [] t8237 = true := by
  decide +kernel
def t8041 : CertTree := (.branch false t17277 [(2,t17278),(3,t17279),(4,t17280),(5,t17281),(7,t17282),(9,t17283)])
theorem t8041_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,0,6,0,2] [] [] t8041 = true := by
  dsimp only [t8041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17277_ok,t17278_ok,t17279_ok,t17280_ok,t17281_ok,t17282_ok,t17283_ok]
  decide +kernel
end Pure12L85
