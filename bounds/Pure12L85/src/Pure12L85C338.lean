import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210657 : CertTree := (.conflictDup 3 7 7 11)
theorem t210657_ok : checkTreeNode 12 85 17 [1,8,0,4,10,12,3,16,6,5,2] [] [] t210657 = true := by
  decide +kernel
def t210656 : CertTree := (.conflictDup 0 3 4 7)
theorem t210656_ok : checkTreeNode 12 85 17 [1,8,16,4,10,12,3,0,6,5,2] [] [] t210656 = true := by
  decide +kernel
def t210655 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t210655_ok : checkTreeNode 12 85 17 [1,8,0,4,10,12,3,0,6,5,2] [16] [] t210655 = true := by
  decide +kernel
def t210654 : CertTree := (.conflictDup 1 4 5 8)
theorem t210654_ok : checkTreeNode 12 85 17 [1,11,10,4,0,6,3,16,8,5,2] [] [] t210654 = true := by
  decide +kernel
def t210653 : CertTree := (.conflictDup 1 4 4 7)
theorem t210653_ok : checkTreeNode 12 85 17 [1,11,10,4,16,6,3,0,8,5,2] [] [] t210653 = true := by
  decide +kernel
def t210652 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t210652_ok : checkTreeNode 12 85 17 [1,11,10,4,0,6,3,0,8,5,2] [16] [] t210652 = true := by
  decide +kernel
def t209530 : CertTree := (.conflictDup 3 6 7 10)
theorem t209530_ok : checkTreeNode 12 85 16 [1,9,0,4,8,14,3,15,6,5,2] [] [] t209530 = true := by
  decide +kernel
def t209529 : CertTree := (.conflictDup 0 3 4 7)
theorem t209529_ok : checkTreeNode 12 85 16 [1,9,15,4,8,14,3,0,6,5,2] [] [] t209529 = true := by
  decide +kernel
def t209528 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209528_ok : checkTreeNode 12 85 16 [1,9,0,4,8,14,3,0,6,5,2] [15] [] t209528 = true := by
  decide +kernel
def t209527 : CertTree := (.conflictDup 0 4 7 11)
theorem t209527_ok : checkTreeNode 12 85 16 [1,9,14,4,8,0,3,15,6,5,2] [] [] t209527 = true := by
  decide +kernel
def t209526 : CertTree := (.conflictDup 2 4 5 7)
theorem t209526_ok : checkTreeNode 12 85 16 [1,9,14,4,8,15,3,0,6,5,2] [] [] t209526 = true := by
  decide +kernel
def t209525 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209525_ok : checkTreeNode 12 85 16 [1,9,14,4,8,0,3,0,6,5,2] [15] [] t209525 = true := by
  decide +kernel
def t209524 : CertTree := (.branch false t210655 [(2,t210656),(7,t210657)])
theorem t209524_ok : checkTreeNode 12 85 16 [1,8,0,4,10,12,3,0,6,5,2] [] [] t209524 = true := by
  dsimp only [t209524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210655_ok,t210656_ok,t210657_ok]
  decide +kernel
def t209523 : CertTree := (.conflictDup 2 5 7 10)
theorem t209523_ok : checkTreeNode 12 85 16 [1,8,12,4,10,0,3,15,6,5,2] [] [] t209523 = true := by
  decide +kernel
def t209522 : CertTree := (.conflictDup 0 4 4 6)
theorem t209522_ok : checkTreeNode 12 85 16 [1,8,12,4,10,15,3,0,6,5,2] [] [] t209522 = true := by
  decide +kernel
def t209521 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t209521_ok : checkTreeNode 12 85 16 [1,8,12,4,10,0,3,0,6,5,2] [15] [] t209521 = true := by
  decide +kernel
def t209520 : CertTree := (.branch false t210652 [(4,t210653),(7,t210654)])
theorem t209520_ok : checkTreeNode 12 85 16 [1,11,10,4,0,6,3,0,8,5,2] [] [] t209520 = true := by
  dsimp only [t209520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210652_ok,t210653_ok,t210654_ok]
  decide +kernel
def t209519 : CertTree := (.conflictDup 1 3 6 8)
theorem t209519_ok : checkTreeNode 12 85 16 [1,12,6,4,0,8,3,15,9,5,2] [] [] t209519 = true := by
  decide +kernel
def t209518 : CertTree := (.conflictDup 0 4 4 6)
theorem t209518_ok : checkTreeNode 12 85 16 [1,12,6,4,15,8,3,0,9,5,2] [] [] t209518 = true := by
  decide +kernel
def t209517 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t209517_ok : checkTreeNode 12 85 16 [1,12,6,4,0,8,3,0,9,5,2] [15] [] t209517 = true := by
  decide +kernel
def t205746 : CertTree := (.dual 8 [(1,p 0x44731439882c518820c2),(1,p 0x318c)] [])
theorem t205746_ok : checkTreeNode 12 85 15 [1,9,0,4,8,0,3,14,6,5,2] [] [] t205746 = true := by
  decide +kernel
def t205745 : CertTree := (.branch false t209528 [(2,t209529),(7,t209530)])
theorem t205745_ok : checkTreeNode 12 85 15 [1,9,0,4,8,14,3,0,6,5,2] [] [] t205745 = true := by
  dsimp only [t205745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209528_ok,t209529_ok,t209530_ok]
  decide +kernel
def t205744 : CertTree := (.branch false t209525 [(5,t209526),(7,t209527)])
theorem t205744_ok : checkTreeNode 12 85 15 [1,9,14,4,8,0,3,0,6,5,2] [] [] t205744 = true := by
  dsimp only [t205744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209525_ok,t209526_ok,t209527_ok]
  decide +kernel
def t205743 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t205743_ok : checkTreeNode 12 85 15 [1,9,0,4,8,0,3,0,6,5,2] [14] [] t205743 = true := by
  decide +kernel
def t205742 : CertTree := (.advance 5 7 t209524)
theorem t205742_ok : checkTreeNode 12 85 15 [1,8,0,4,10,12,3,0,6,5,2] [] [] t205742 = true := by
  dsimp only [t205742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209524_ok]
  decide +kernel
def t205741 : CertTree := (.branch false t209521 [(5,t209522),(7,t209523)])
theorem t205741_ok : checkTreeNode 12 85 15 [1,8,12,4,10,0,3,0,6,5,2] [] [] t205741 = true := by
  dsimp only [t205741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209521_ok,t209522_ok,t209523_ok]
  decide +kernel
def t205740 : CertTree := (.conflictDup 0 3 8 10)
theorem t205740_ok : checkTreeNode 12 85 15 [1,10,8,4,13,0,3,6,14,5,2] [] [] t205740 = true := by
  decide +kernel
def t205739 : CertTree := (.conflictDup 0 4 5 8)
theorem t205739_ok : checkTreeNode 12 85 15 [1,10,8,4,13,14,3,6,0,5,2] [] [] t205739 = true := by
  decide +kernel
def t205738 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t205738_ok : checkTreeNode 12 85 15 [1,10,8,4,13,0,3,6,0,5,2] [14] [] t205738 = true := by
  decide +kernel
def t205737 : CertTree := (.advance 8 11 t209520)
theorem t205737_ok : checkTreeNode 12 85 15 [1,11,10,4,0,6,3,0,8,5,2] [] [] t205737 = true := by
  dsimp only [t205737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209520_ok]
  decide +kernel
def t205736 : CertTree := (.conflictDup 3 6 7 9)
theorem t205736_ok : checkTreeNode 12 85 15 [1,10,0,4,12,6,3,14,8,5,2] [] [] t205736 = true := by
  decide +kernel
def t205735 : CertTree := (.conflictDup 2 4 4 6)
theorem t205735_ok : checkTreeNode 12 85 15 [1,10,14,4,12,6,3,0,8,5,2] [] [] t205735 = true := by
  decide +kernel
def t205734 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205734_ok : checkTreeNode 12 85 15 [1,10,0,4,12,6,3,0,8,5,2] [14] [] t205734 = true := by
  decide +kernel
def t205733 : CertTree := (.conflictDup 0 4 7 10)
theorem t205733_ok : checkTreeNode 12 85 15 [1,10,12,4,0,6,3,14,8,5,2] [] [] t205733 = true := by
  decide +kernel
def t205732 : CertTree := (.conflictDup 0 3 4 7)
theorem t205732_ok : checkTreeNode 12 85 15 [1,10,12,4,14,6,3,0,8,5,2] [] [] t205732 = true := by
  decide +kernel
def t205731 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205731_ok : checkTreeNode 12 85 15 [1,10,12,4,0,6,3,0,8,5,2] [14] [] t205731 = true := by
  decide +kernel
def t205730 : CertTree := (.branch false t209517 [(4,t209518),(7,t209519)])
theorem t205730_ok : checkTreeNode 12 85 15 [1,12,6,4,0,8,3,0,9,5,2] [] [] t205730 = true := by
  dsimp only [t205730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209517_ok,t209518_ok,t209519_ok]
  decide +kernel
def t195749 : CertTree := (.branch false t205743 [(2,t205744),(5,t205745),(7,t205746)])
theorem t195749_ok : checkTreeNode 12 85 14 [1,9,0,4,8,0,3,0,6,5,2] [] [] t195749 = true := by
  dsimp only [t195749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205743_ok,t205744_ok,t205745_ok,t205746_ok]
  decide +kernel
def t195748 : CertTree := (.advance 3 5 t205742)
theorem t195748_ok : checkTreeNode 12 85 14 [1,8,0,4,10,12,3,0,6,5,2] [] [] t195748 = true := by
  dsimp only [t195748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205742_ok]
  decide +kernel
def t195747 : CertTree := (.advance 3 5 t205741)
theorem t195747_ok : checkTreeNode 12 85 14 [1,8,12,4,10,0,3,0,6,5,2] [] [] t195747 = true := by
  dsimp only [t195747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205741_ok]
  decide +kernel
def t195746 : CertTree := (.conflictDup 1 3 8 10)
theorem t195746_ok : checkTreeNode 12 85 14 [1,10,8,4,0,0,3,6,13,5,2] [] [] t195746 = true := by
  decide +kernel
def t195745 : CertTree := (.conflictDup 1 4 5 8)
theorem t195745_ok : checkTreeNode 12 85 14 [1,10,8,4,0,13,3,6,0,5,2] [] [] t195745 = true := by
  decide +kernel
def t195744 : CertTree := (.branch false t205738 [(5,t205739),(8,t205740)])
theorem t195744_ok : checkTreeNode 12 85 14 [1,10,8,4,13,0,3,6,0,5,2] [] [] t195744 = true := by
  dsimp only [t195744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205738_ok,t205739_ok,t205740_ok]
  decide +kernel
def t195743 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t195743_ok : checkTreeNode 12 85 14 [1,10,8,4,0,0,3,6,0,5,2] [13] [] t195743 = true := by
  decide +kernel
def t195742 : CertTree := (.advance 2 4 t205737)
theorem t195742_ok : checkTreeNode 12 85 14 [1,11,10,4,0,6,3,0,8,5,2] [] [] t195742 = true := by
  dsimp only [t195742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205737_ok]
  decide +kernel
def t195741 : CertTree := (.branch false t205734 [(2,t205735),(7,t205736)])
theorem t195741_ok : checkTreeNode 12 85 14 [1,10,0,4,12,6,3,0,8,5,2] [] [] t195741 = true := by
  dsimp only [t195741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205734_ok,t205735_ok,t205736_ok]
  decide +kernel
def t195740 : CertTree := (.branch false t205731 [(4,t205732),(7,t205733)])
theorem t195740_ok : checkTreeNode 12 85 14 [1,10,12,4,0,6,3,0,8,5,2] [] [] t195740 = true := by
  dsimp only [t195740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205731_ok,t205732_ok,t205733_ok]
  decide +kernel
def t195739 : CertTree := (.conflictDup 1 3 8 10)
theorem t195739_ok : checkTreeNode 12 85 14 [1,10,8,4,0,6,3,0,13,5,2] [] [] t195739 = true := by
  decide +kernel
def t195738 : CertTree := (.conflictDup 1 4 5 8)
theorem t195738_ok : checkTreeNode 12 85 14 [1,10,8,4,0,6,3,13,0,5,2] [] [] t195738 = true := by
  decide +kernel
def t195737 : CertTree := (.conflictDup 1 4 4 7)
theorem t195737_ok : checkTreeNode 12 85 14 [1,10,8,4,13,6,3,0,0,5,2] [] [] t195737 = true := by
  decide +kernel
def t195736 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t195736_ok : checkTreeNode 12 85 14 [1,10,8,4,0,6,3,0,0,5,2] [13] [] t195736 = true := by
  decide +kernel
def t195735 : CertTree := (.conflictDup 5 7 8 10)
theorem t195735_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,3,12,11,5,2] [] [] t195735 = true := by
  decide +kernel
def t195734 : CertTree := (.conflictDup 2 5 7 9)
theorem t195734_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,3,12,11,5,2] [] [] t195734 = true := by
  decide +kernel
def t195733 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t195733_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,3,12,11,5,2] [13] [] t195733 = true := by
  decide +kernel
def t195732 : CertTree := (.advance 8 10 t205730)
theorem t195732_ok : checkTreeNode 12 85 14 [1,12,6,4,0,8,3,0,9,5,2] [] [] t195732 = true := by
  dsimp only [t195732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205730_ok]
  decide +kernel
def t175175 : CertTree := (.advance 8 11 t195749)
theorem t175175_ok : checkTreeNode 12 85 13 [1,9,0,4,8,0,3,0,6,5,2] [] [] t175175 = true := by
  dsimp only [t175175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195749_ok]
  decide +kernel
def t175174 : CertTree := (.dual 10003 [(476,p 0x4c831439882c418820c2),(953,p 0x44731431882c418820c2)] [])
theorem t175174_ok : checkTreeNode 12 85 13 [1,8,0,4,10,0,3,12,6,5,2] [] [] t175174 = true := by
  decide +kernel
def t175173 : CertTree := (.advance 8 11 t195748)
theorem t175173_ok : checkTreeNode 12 85 13 [1,8,0,4,10,12,3,0,6,5,2] [] [] t175173 = true := by
  dsimp only [t175173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195748_ok]
  decide +kernel
def t175172 : CertTree := (.advance 8 11 t195747)
theorem t175172_ok : checkTreeNode 12 85 13 [1,8,12,4,10,0,3,0,6,5,2] [] [] t175172 = true := by
  dsimp only [t175172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195747_ok]
  decide +kernel
def t175171 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175171_ok : checkTreeNode 12 85 13 [1,8,0,4,10,0,3,0,6,5,2] [12] [] t175171 = true := by
  decide +kernel
def t175170 : CertTree := (.branch false t195743 [(4,t195744),(5,t195745),(8,t195746)])
theorem t175170_ok : checkTreeNode 12 85 13 [1,10,8,4,0,0,3,6,0,5,2] [] [] t175170 = true := by
  dsimp only [t175170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195743_ok,t195744_ok,t195745_ok,t195746_ok]
  decide +kernel
def t175169 : CertTree := (.advance 8 10 t195742)
theorem t175169_ok : checkTreeNode 12 85 13 [1,11,10,4,0,6,3,0,8,5,2] [] [] t175169 = true := by
  dsimp only [t175169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195742_ok]
  decide +kernel
def t175168 : CertTree := (.conflictDup 6 8 8 11)
theorem t175168_ok : checkTreeNode 12 85 13 [1,10,0,4,0,6,3,12,8,5,2] [] [] t175168 = true := by
  decide +kernel
def t175167 : CertTree := (.advance 8 10 t195741)
theorem t175167_ok : checkTreeNode 12 85 13 [1,10,0,4,12,6,3,0,8,5,2] [] [] t175167 = true := by
  dsimp only [t175167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195741_ok]
  decide +kernel
def t175166 : CertTree := (.advance 8 10 t195740)
theorem t175166_ok : checkTreeNode 12 85 13 [1,10,12,4,0,6,3,0,8,5,2] [] [] t175166 = true := by
  dsimp only [t175166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195740_ok]
  decide +kernel
def t175165 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175165_ok : checkTreeNode 12 85 13 [1,10,0,4,0,6,3,0,8,5,2] [12] [] t175165 = true := by
  decide +kernel
def t175164 : CertTree := (.branch false t195736 [(4,t195737),(7,t195738),(8,t195739)])
theorem t175164_ok : checkTreeNode 12 85 13 [1,10,8,4,0,6,3,0,0,5,2] [] [] t175164 = true := by
  dsimp only [t175164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195736_ok,t195737_ok,t195738_ok,t195739_ok]
  decide +kernel
def t175163 : CertTree := (.branch false t195733 [(2,t195734),(5,t195735)])
theorem t175163_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,3,12,11,5,2] [] [] t175163 = true := by
  dsimp only [t175163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195733_ok,t195734_ok,t195735_ok]
  decide +kernel
def t175162 : CertTree := (.conflictDup 4 6 8 11)
theorem t175162_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,3,0,11,5,2] [] [] t175162 = true := by
  decide +kernel
def t175161 : CertTree := (.conflictDup 2 4 8 10)
theorem t175161_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,3,0,11,5,2] [] [] t175161 = true := by
  decide +kernel
def t175160 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175160_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,3,0,11,5,2] [12] [] t175160 = true := by
  decide +kernel
def t175159 : CertTree := (.conflictDup 4 6 8 10)
theorem t175159_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,3,0,12,5,2] [] [] t175159 = true := by
  decide +kernel
def t175158 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t175158_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,3,12,0,5,2] [] [] t175158 = true := by
  decide +kernel
def t175157 : CertTree := (.conflictDup 1 3 4 7)
theorem t175157_ok : checkTreeNode 12 85 13 [1,8,12,4,6,11,3,0,0,5,2] [] [] t175157 = true := by
  decide +kernel
def t175156 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t175156_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,3,0,0,5,2] [12] [] t175156 = true := by
  decide +kernel
def t175155 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t175155_ok : checkTreeNode 12 85 13 [1,0,6,4,0,8,3,12,9,5,2] [] [] t175155 = true := by
  decide +kernel
def t175154 : CertTree := (.conflictDup 3 5 8 11)
theorem t175154_ok : checkTreeNode 12 85 13 [1,0,6,4,12,8,3,0,9,5,2] [] [] t175154 = true := by
  decide +kernel
def t175153 : CertTree := (.advance 0 2 t195732)
theorem t175153_ok : checkTreeNode 12 85 13 [1,12,6,4,0,8,3,0,9,5,2] [] [] t175153 = true := by
  dsimp only [t175153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195732_ok]
  decide +kernel
def t175152 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t175152_ok : checkTreeNode 12 85 13 [1,0,6,4,0,8,3,0,9,5,2] [12] [] t175152 = true := by
  decide +kernel
def t141471 : CertTree := (.advance 3 5 t175175)
theorem t141471_ok : checkTreeNode 12 85 12 [1,9,0,4,8,0,3,0,6,5,2] [] [] t141471 = true := by
  dsimp only [t141471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175175_ok]
  decide +kernel
def t141470 : CertTree := (.branch false t175171 [(2,t175172),(5,t175173),(7,t175174)])
theorem t141470_ok : checkTreeNode 12 85 12 [1,8,0,4,10,0,3,0,6,5,2] [] [] t141470 = true := by
  dsimp only [t141470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175171_ok,t175172_ok,t175173_ok,t175174_ok]
  decide +kernel
def t141469 : CertTree := (.advance 2 4 t175170)
theorem t141469_ok : checkTreeNode 12 85 12 [1,10,8,4,0,0,3,6,0,5,2] [] [] t141469 = true := by
  dsimp only [t141469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175170_ok]
  decide +kernel
def t141468 : CertTree := (.conflictDup 2 4 6 8)
theorem t141468_ok : checkTreeNode 12 85 12 [1,0,10,4,0,6,3,11,8,5,2] [] [] t141468 = true := by
  decide +kernel
def t141467 : CertTree := (.conflictDup 3 5 8 11)
theorem t141467_ok : checkTreeNode 12 85 12 [1,0,10,4,11,6,3,0,8,5,2] [] [] t141467 = true := by
  decide +kernel
def t141466 : CertTree := (.advance 0 2 t175169)
theorem t141466_ok : checkTreeNode 12 85 12 [1,11,10,4,0,6,3,0,8,5,2] [] [] t141466 = true := by
  dsimp only [t141466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175169_ok]
  decide +kernel
def t141465 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141465_ok : checkTreeNode 12 85 12 [1,0,10,4,0,6,3,0,8,5,2] [11] [] t141465 = true := by
  decide +kernel
def t141464 : CertTree := (.branch false t175165 [(2,t175166),(4,t175167),(7,t175168)])
theorem t141464_ok : checkTreeNode 12 85 12 [1,10,0,4,0,6,3,0,8,5,2] [] [] t141464 = true := by
  dsimp only [t141464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175165_ok,t175166_ok,t175167_ok,t175168_ok]
  decide +kernel
def t141463 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141463_ok : checkTreeNode 12 85 12 [1,0,8,4,0,6,3,11,10,5,2] [] [] t141463 = true := by
  decide +kernel
def t141462 : CertTree := (.conflictDup 4 6 8 11)
theorem t141462_ok : checkTreeNode 12 85 12 [1,0,8,4,11,6,3,0,10,5,2] [] [] t141462 = true := by
  decide +kernel
def t141461 : CertTree := (.conflictDup 0 2 2 4)
theorem t141461_ok : checkTreeNode 12 85 12 [1,11,8,4,0,6,3,0,10,5,2] [] [] t141461 = true := by
  decide +kernel
def t141460 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141460_ok : checkTreeNode 12 85 12 [1,0,8,4,0,6,3,0,10,5,2] [11] [] t141460 = true := by
  decide +kernel
def t141459 : CertTree := (.advance 2 4 t175164)
theorem t141459_ok : checkTreeNode 12 85 12 [1,10,8,4,0,6,3,0,0,5,2] [] [] t141459 = true := by
  dsimp only [t141459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175164_ok]
  decide +kernel
def t141458 : CertTree := (.branch false t175160 [(2,t175161),(5,t175162),(7,t175163)])
theorem t141458_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,3,0,11,5,2] [] [] t141458 = true := by
  dsimp only [t141458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175160_ok,t175161_ok,t175162_ok,t175163_ok]
  decide +kernel
def t141457 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t141457_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,3,11,0,5,2] [] [] t141457 = true := by
  decide +kernel
def t141456 : CertTree := (.branch false t175156 [(2,t175157),(7,t175158),(8,t175159)])
theorem t141456_ok : checkTreeNode 12 85 12 [1,8,0,4,6,11,3,0,0,5,2] [] [] t141456 = true := by
  dsimp only [t141456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175156_ok,t175157_ok,t175158_ok,t175159_ok]
  decide +kernel
def t141455 : CertTree := (.dual 8 [(1,p 0x175ca41c88e62873103186)] [])
theorem t141455_ok : checkTreeNode 12 85 12 [1,8,11,4,6,0,3,0,0,5,2] [] [] t141455 = true := by
  decide +kernel
def t141454 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141454_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,3,0,0,5,2] [11] [] t141454 = true := by
  decide +kernel
def t141453 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t141453_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,3,11,8,5,2] [] [] t141453 = true := by
  decide +kernel
def t141452 : CertTree := (.conflictDup 3 5 8 11)
theorem t141452_ok : checkTreeNode 12 85 12 [1,0,6,4,11,9,3,0,8,5,2] [] [] t141452 = true := by
  decide +kernel
def t141451 : CertTree := (.conflictDup 0 2 5 7)
theorem t141451_ok : checkTreeNode 12 85 12 [1,11,6,4,0,9,3,0,8,5,2] [] [] t141451 = true := by
  decide +kernel
def t141450 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t141450_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,3,0,8,5,2] [11] [] t141450 = true := by
  decide +kernel
def t141449 : CertTree := (.branch false t175152 [(1,t175153),(4,t175154),(7,t175155)])
theorem t141449_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,3,0,9,5,2] [] [] t141449 = true := by
  dsimp only [t141449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175152_ok,t175153_ok,t175154_ok,t175155_ok]
  decide +kernel
def t102503 : CertTree := (.advance 8 10 t141471)
theorem t102503_ok : checkTreeNode 12 85 11 [1,9,0,4,8,0,3,0,6,5,2] [] [] t102503 = true := by
  dsimp only [t102503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141471_ok]
  decide +kernel
def t102502 : CertTree := (.conflictDup 6 8 8 11)
theorem t102502_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,3,10,6,5,2] [] [] t102502 = true := by
  decide +kernel
def t102501 : CertTree := (.conflictDup 5 7 8 11)
theorem t102501_ok : checkTreeNode 12 85 11 [1,8,0,4,0,10,3,0,6,5,2] [] [] t102501 = true := by
  decide +kernel
def t102500 : CertTree := (.advance 8 10 t141470)
theorem t102500_ok : checkTreeNode 12 85 11 [1,8,0,4,10,0,3,0,6,5,2] [] [] t102500 = true := by
  dsimp only [t102500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141470_ok]
  decide +kernel
def t102499 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t102499_ok : checkTreeNode 12 85 11 [1,8,10,4,0,0,3,0,6,5,2] [] [] t102499 = true := by
  decide +kernel
def t102498 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102498_ok : checkTreeNode 12 85 11 [1,8,0,4,0,0,3,0,6,5,2] [10] [] t102498 = true := by
  decide +kernel
def t102497 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t102497_ok : checkTreeNode 12 85 11 [1,0,8,4,0,0,3,6,10,5,2] [] [] t102497 = true := by
  decide +kernel
def t102496 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d262241481ca3162882),(1,p 0x25290a1082)] [])
theorem t102496_ok : checkTreeNode 12 85 11 [1,0,8,4,0,10,3,6,0,5,2] [] [] t102496 = true := by
  decide +kernel
def t102495 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t102495_ok : checkTreeNode 12 85 11 [1,0,8,4,10,0,3,6,0,5,2] [] [] t102495 = true := by
  decide +kernel
def t102494 : CertTree := (.advance 0 2 t141469)
theorem t102494_ok : checkTreeNode 12 85 11 [1,10,8,4,0,0,3,6,0,5,2] [] [] t102494 = true := by
  dsimp only [t102494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141469_ok]
  decide +kernel
def t102493 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t102493_ok : checkTreeNode 12 85 11 [1,0,8,4,0,0,3,6,0,5,2] [10] [] t102493 = true := by
  decide +kernel
def t102492 : CertTree := (.conflictDup 6 8 8 10)
theorem t102492_ok : checkTreeNode 12 85 11 [1,0,0,4,0,6,3,10,8,5,2] [] [] t102492 = true := by
  decide +kernel
def t102491 : CertTree := (.dual 2 [(1,p 0x44841c48a1082)] [])
theorem t102491_ok : checkTreeNode 12 85 11 [1,0,0,4,10,6,3,0,8,5,2] [] [] t102491 = true := by
  decide +kernel
def t102490 : CertTree := (.branch false t141465 [(1,t141466),(4,t141467),(7,t141468)])
theorem t102490_ok : checkTreeNode 12 85 11 [1,0,10,4,0,6,3,0,8,5,2] [] [] t102490 = true := by
  dsimp only [t102490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141465_ok,t141466_ok,t141467_ok,t141468_ok]
  decide +kernel
def t102489 : CertTree := (.advance 0 2 t141464)
theorem t102489_ok : checkTreeNode 12 85 11 [1,10,0,4,0,6,3,0,8,5,2] [] [] t102489 = true := by
  dsimp only [t102489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141464_ok]
  decide +kernel
def t102488 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t102488_ok : checkTreeNode 12 85 11 [1,0,0,4,0,6,3,0,8,5,2] [10] [] t102488 = true := by
  decide +kernel
def t102487 : CertTree := (.branch false t141460 [(1,t141461),(4,t141462),(7,t141463)])
theorem t102487_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,3,0,10,5,2] [] [] t102487 = true := by
  dsimp only [t102487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141460_ok,t141461_ok,t141462_ok,t141463_ok]
  decide +kernel
def t102486 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d262241481ca3162882),(1,p 0x25290a1082)] [])
theorem t102486_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,3,10,0,5,2] [] [] t102486 = true := by
  decide +kernel
def t102485 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t102485_ok : checkTreeNode 12 85 11 [1,0,8,4,10,6,3,0,0,5,2] [] [] t102485 = true := by
  decide +kernel
def t102484 : CertTree := (.advance 0 2 t141459)
theorem t102484_ok : checkTreeNode 12 85 11 [1,10,8,4,0,6,3,0,0,5,2] [] [] t102484 = true := by
  dsimp only [t102484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141459_ok]
  decide +kernel
def t102483 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t102483_ok : checkTreeNode 12 85 11 [1,0,8,4,0,6,3,0,0,5,2] [10] [] t102483 = true := by
  decide +kernel
def t102482 : CertTree := (.branch false t141454 [(2,t141455),(5,t141456),(7,t141457),(8,t141458)])
theorem t102482_ok : checkTreeNode 12 85 11 [1,8,0,4,6,0,3,0,0,5,2] [] [] t102482 = true := by
  dsimp only [t102482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141454_ok,t141455_ok,t141456_ok,t141457_ok,t141458_ok]
  decide +kernel
def t102481 : CertTree := (.branch false t141450 [(1,t141451),(4,t141452),(7,t141453)])
theorem t102481_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,3,0,8,5,2] [] [] t102481 = true := by
  dsimp only [t102481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141450_ok,t141451_ok,t141452_ok,t141453_ok]
  decide +kernel
def t102480 : CertTree := (.advance 5 7 t141449)
theorem t102480_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,3,0,9,5,2] [] [] t102480 = true := by
  dsimp only [t102480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141449_ok]
  decide +kernel
def t64475 : CertTree := (.conflictDup 3 5 6 8)
theorem t64475_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,3,9,6,5,2] [] [] t64475 = true := by
  decide +kernel
def t64474 : CertTree := (.conflictDup 3 5 5 7)
theorem t64474_ok : checkTreeNode 12 85 10 [1,0,0,4,8,9,3,0,6,5,2] [] [] t64474 = true := by
  decide +kernel
def t64473 : CertTree := (.conflictDup 2 4 8 11)
theorem t64473_ok : checkTreeNode 12 85 10 [1,0,9,4,8,0,3,0,6,5,2] [] [] t64473 = true := by
  decide +kernel
def t64472 : CertTree := (.advance 0 2 t102503)
theorem t64472_ok : checkTreeNode 12 85 10 [1,9,0,4,8,0,3,0,6,5,2] [] [] t64472 = true := by
  dsimp only [t64472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102503_ok]
  decide +kernel
def t64471 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t64471_ok : checkTreeNode 12 85 10 [1,0,0,4,8,0,3,0,6,5,2] [9] [] t64471 = true := by
  decide +kernel
def t64470 : CertTree := (.conflictDup 2 4 6 8)
theorem t64470_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,3,9,6,5,2] [] [] t64470 = true := by
  decide +kernel
def t64469 : CertTree := (.conflictDup 2 4 5 7)
theorem t64469_ok : checkTreeNode 12 85 10 [1,0,8,4,0,9,3,0,6,5,2] [] [] t64469 = true := by
  decide +kernel
def t64468 : CertTree := (.conflictDup 3 5 8 11)
theorem t64468_ok : checkTreeNode 12 85 10 [1,0,8,4,9,0,3,0,6,5,2] [] [] t64468 = true := by
  decide +kernel
def t64467 : CertTree := (.dual 4 [(2,p 0x44841c7962948)] [])
theorem t64467_ok : checkTreeNode 12 85 10 [1,9,8,4,0,0,3,0,6,5,2] [] [] t64467 = true := by
  decide +kernel
def t64466 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t64466_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,3,0,6,5,2] [9] [] t64466 = true := by
  decide +kernel
def t64465 : CertTree := (.branch false t102498 [(2,t102499),(4,t102500),(5,t102501),(7,t102502)])
theorem t64465_ok : checkTreeNode 12 85 10 [1,8,0,4,0,0,3,0,6,5,2] [] [] t64465 = true := by
  dsimp only [t64465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102498_ok,t102499_ok,t102500_ok,t102501_ok,t102502_ok]
  decide +kernel
def t64464 : CertTree := (.branch false t102493 [(1,t102494),(4,t102495),(5,t102496),(8,t102497)])
theorem t64464_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,3,6,0,5,2] [] [] t64464 = true := by
  dsimp only [t64464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102493_ok,t102494_ok,t102495_ok,t102496_ok,t102497_ok]
  decide +kernel
def t64463 : CertTree := (.branch false t102488 [(1,t102489),(2,t102490),(4,t102491),(7,t102492)])
theorem t64463_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,3,0,8,5,2] [] [] t64463 = true := by
  dsimp only [t64463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102488_ok,t102489_ok,t102490_ok,t102491_ok,t102492_ok]
  decide +kernel
def t64462 : CertTree := (.branch false t102483 [(1,t102484),(4,t102485),(7,t102486),(8,t102487)])
theorem t64462_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,3,0,0,5,2] [] [] t64462 = true := by
  dsimp only [t64462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102483_ok,t102484_ok,t102485_ok,t102486_ok,t102487_ok]
  decide +kernel
def t64461 : CertTree := (.dual 10003 [(526,p 0x99062883106962882),(527,p 0x89062873105962882)] [])
theorem t64461_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,3,9,8,5,2] [] [] t64461 = true := by
  decide +kernel
def t64460 : CertTree := (.conflictDup 4 6 8 11)
theorem t64460_ok : checkTreeNode 12 85 10 [1,0,0,4,6,9,3,0,8,5,2] [] [] t64460 = true := by
  decide +kernel
def t64459 : CertTree := (.conflictDup 2 4 8 10)
theorem t64459_ok : checkTreeNode 12 85 10 [1,0,9,4,6,0,3,0,8,5,2] [] [] t64459 = true := by
  decide +kernel
def t64458 : CertTree := (.conflictDup 0 2 3 5)
theorem t64458_ok : checkTreeNode 12 85 10 [1,9,0,4,6,0,3,0,8,5,2] [] [] t64458 = true := by
  decide +kernel
def t64457 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t64457_ok : checkTreeNode 12 85 10 [1,0,0,4,6,0,3,0,8,5,2] [9] [] t64457 = true := by
  decide +kernel
def t64456 : CertTree := (.advance 3 5 t102482)
theorem t64456_ok : checkTreeNode 12 85 10 [1,8,0,4,6,0,3,0,0,5,2] [] [] t64456 = true := by
  dsimp only [t64456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102482_ok]
  decide +kernel
def t64455 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64455_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,3,9,8,5,2] [] [] t64455 = true := by
  decide +kernel
def t64454 : CertTree := (.advance 2 4 t102481)
theorem t64454_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,3,0,8,5,2] [] [] t64454 = true := by
  dsimp only [t64454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102481_ok]
  decide +kernel
def t64453 : CertTree := (.conflictDup 3 5 8 10)
theorem t64453_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,3,0,8,5,2] [] [] t64453 = true := by
  decide +kernel
def t64452 : CertTree := (.conflictDup 1 3 8 11)
theorem t64452_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,3,0,8,5,2] [] [] t64452 = true := by
  decide +kernel
def t64451 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394818a3162882),(1,p 0x5c941c89e314814a3122082),(2,p 0x2e420e44f18a4122082),(3,p 0x22420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t64451_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,3,0,8,5,2] [9] [] t64451 = true := by
  decide +kernel
def t64450 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64450_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,3,8,9,5,2] [] [] t64450 = true := by
  decide +kernel
def t64449 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca3162882),(294,p 0x5cb4a05a4e25261e394818a3122082),(1765,p 0xa1082)] [])
theorem t64449_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,3,8,0,5,2] [] [] t64449 = true := by
  decide +kernel
def t64448 : CertTree := (.dual 10000 [(893,p 0x5cb4a05a4e44831439881cc3162882),(178,p 0x2e5a502d2722398a18c4162882),(358,p 0x25290e1882)] [])
theorem t64448_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,3,8,0,5,2] [] [] t64448 = true := by
  decide +kernel
def t64447 : CertTree := (.conflictDup 0 2 2 4)
theorem t64447_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,3,8,0,5,2] [] [] t64447 = true := by
  decide +kernel
def t64446 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t64446_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,3,8,0,5,2] [9] [] t64446 = true := by
  decide +kernel
def t64445 : CertTree := (.advance 2 4 t102480)
theorem t64445_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,3,0,9,5,2] [] [] t64445 = true := by
  dsimp only [t64445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102480_ok]
  decide +kernel
def t64444 : CertTree := (.dual 9998 [(588,p 0x5cb4a05a4e2d262241481ca3162882),(294,p 0x5cb4a05a4e25261e394818a3122082),(1765,p 0xa1082)] [])
theorem t64444_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,3,9,0,5,2] [] [] t64444 = true := by
  decide +kernel
def t64443 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t64443_ok : checkTreeNode 12 85 10 [1,0,6,4,9,8,3,0,0,5,2] [] [] t64443 = true := by
  decide +kernel
def t64442 : CertTree := (.conflictDup 0 2 2 4)
theorem t64442_ok : checkTreeNode 12 85 10 [1,9,6,4,0,8,3,0,0,5,2] [] [] t64442 = true := by
  decide +kernel
def t64441 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t64441_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,3,0,0,5,2] [9] [] t64441 = true := by
  decide +kernel
def t34507 : CertTree := (.conflictDup 6 8 8 10)
theorem t34507_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,3,8,6,5,2] [] [] t34507 = true := by
  decide +kernel
def t34506 : CertTree := (.conflictDup 5 7 8 10)
theorem t34506_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,3,0,6,5,2] [] [] t34506 = true := by
  decide +kernel
def t34505 : CertTree := (.branch false t64471 [(1,t64472),(2,t64473),(5,t64474),(7,t64475)])
theorem t34505_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,3,0,6,5,2] [] [] t34505 = true := by
  dsimp only [t34505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64471_ok,t64472_ok,t64473_ok,t64474_ok,t64475_ok]
  decide +kernel
def t34504 : CertTree := (.branch false t64466 [(1,t64467),(4,t64468),(5,t64469),(7,t64470)])
theorem t34504_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,3,0,6,5,2] [] [] t34504 = true := by
  dsimp only [t34504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64466_ok,t64467_ok,t64468_ok,t64469_ok,t64470_ok]
  decide +kernel
def t34503 : CertTree := (.advance 0 2 t64465)
theorem t34503_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,3,0,6,5,2] [] [] t34503 = true := by
  dsimp only [t34503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64465_ok]
  decide +kernel
def t34502 : CertTree := (.dual 48 [(2,p 0xb9683934472906962882),(1,p 0xb9283913c62905922082),(2,p 0xb9083913c62904922082),(3,p 0x890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34502_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,3,0,6,5,2] [8] [] t34502 = true := by
  decide +kernel
def t34501 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t34501_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,3,6,8,5,2] [] [] t34501 = true := by
  decide +kernel
def t34500 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t34500_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,3,6,0,5,2] [] [] t34500 = true := by
  decide +kernel
def t34499 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34499_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,3,6,0,5,2] [] [] t34499 = true := by
  decide +kernel
def t34498 : CertTree := (.advance 6 8 t64464)
theorem t34498_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,3,6,0,5,2] [] [] t34498 = true := by
  dsimp only [t34498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64464_ok]
  decide +kernel
def t34497 : CertTree := (.conflictDup 0 2 6 8)
theorem t34497_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,3,6,0,5,2] [] [] t34497 = true := by
  decide +kernel
def t34496 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t34496_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,3,6,0,5,2] [8] [] t34496 = true := by
  decide +kernel
def t34495 : CertTree := (.advance 5 7 t64463)
theorem t34495_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,3,0,8,5,2] [] [] t34495 = true := by
  dsimp only [t34495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64463_ok]
  decide +kernel
def t34494 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t34494_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,3,8,0,5,2] [] [] t34494 = true := by
  decide +kernel
def t34493 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t34493_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,3,0,0,5,2] [] [] t34493 = true := by
  decide +kernel
def t34492 : CertTree := (.advance 5 7 t64462)
theorem t34492_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,3,0,0,5,2] [] [] t34492 = true := by
  dsimp only [t34492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64462_ok]
  decide +kernel
def t34491 : CertTree := (.conflictDup 0 2 5 7)
theorem t34491_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,3,0,0,5,2] [] [] t34491 = true := by
  decide +kernel
def t34490 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t34490_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,3,0,0,5,2] [8] [] t34490 = true := by
  decide +kernel
def t34489 : CertTree := (.branch false t64457 [(1,t64458),(2,t64459),(5,t64460),(7,t64461)])
theorem t34489_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,3,0,8,5,2] [] [] t34489 = true := by
  dsimp only [t34489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64457_ok,t64458_ok,t64459_ok,t64460_ok,t64461_ok]
  decide +kernel
def t34488 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062883105962882)] [])
theorem t34488_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,3,8,0,5,2] [] [] t34488 = true := by
  decide +kernel
def t34487 : CertTree := (.dual 9998 [(403,p 0xbae5a0e290610828841079a3082),(242,p 0x2e99083884185922082),(1532,p 0x1744841c48a1082),(726,p 0x21080a1082)] [])
theorem t34487_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,3,0,0,5,2] [] [] t34487 = true := by
  decide +kernel
def t34486 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t34486_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,3,0,0,5,2] [] [] t34486 = true := by
  decide +kernel
def t34485 : CertTree := (.advance 0 2 t64456)
theorem t34485_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,3,0,0,5,2] [] [] t34485 = true := by
  dsimp only [t34485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64456_ok]
  decide +kernel
def t34484 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t34484_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,3,0,0,5,2] [8] [] t34484 = true := by
  decide +kernel
def t34483 : CertTree := (.branch false t64451 [(1,t64452),(4,t64453),(5,t64454),(7,t64455)])
theorem t34483_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,3,0,8,5,2] [] [] t34483 = true := by
  dsimp only [t34483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64451_ok,t64452_ok,t64453_ok,t64454_ok,t64455_ok]
  decide +kernel
def t34482 : CertTree := (.branch false t64446 [(1,t64447),(4,t64448),(5,t64449),(8,t64450)])
theorem t34482_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,3,8,0,5,2] [] [] t34482 = true := by
  dsimp only [t34482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64446_ok,t64447_ok,t64448_ok,t64449_ok,t64450_ok]
  decide +kernel
def t34481 : CertTree := (.branch false t64441 [(1,t64442),(4,t64443),(7,t64444),(8,t64445)])
theorem t34481_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,3,0,0,5,2] [] [] t34481 = true := by
  dsimp only [t34481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64441_ok,t64442_ok,t64443_ok,t64444_ok,t64445_ok]
  decide +kernel
def t34480 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t34480_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,3,0,0,5,2] [] [] t34480 = true := by
  decide +kernel
def t34479 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t34479_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,3,0,0,5,2] [] [] t34479 = true := by
  decide +kernel
def t34478 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394818a3162882),(1,p 0x175c941c89e314814a3122082),(2,p 0xbae420e44f18a4122082),(3,p 0xba2420e3cd14a40e1882),(1,p 0x10840d14a50a1082)] [])
theorem t34478_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,3,0,0,5,2] [8] [] t34478 = true := by
  decide +kernel
def t17440 : CertTree := (.branch false t34502 [(1,t34503),(2,t34504),(4,t34505),(5,t34506),(7,t34507)])
theorem t17440_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,3,0,6,5,2] [] [] t17440 = true := by
  dsimp only [t17440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34502_ok,t34503_ok,t34504_ok,t34505_ok,t34506_ok,t34507_ok]
  decide +kernel
def t17439 : CertTree := (.branch false t34496 [(1,t34497),(2,t34498),(4,t34499),(5,t34500),(8,t34501)])
theorem t17439_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,3,6,0,5,2] [] [] t17439 = true := by
  dsimp only [t17439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34496_ok,t34497_ok,t34498_ok,t34499_ok,t34500_ok,t34501_ok]
  decide +kernel
def t17438 : CertTree := (.branch false t34490 [(1,t34491),(2,t34492),(4,t34493),(7,t34494),(8,t34495)])
theorem t17438_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,3,0,0,5,2] [] [] t17438 = true := by
  dsimp only [t17438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34490_ok,t34491_ok,t34492_ok,t34493_ok,t34494_ok,t34495_ok]
  decide +kernel
def t17437 : CertTree := (.branch false t34484 [(1,t34485),(2,t34486),(5,t34487),(7,t34488),(8,t34489)])
theorem t17437_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,3,0,0,5,2] [] [] t17437 = true := by
  dsimp only [t17437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34484_ok,t34485_ok,t34486_ok,t34487_ok,t34488_ok,t34489_ok]
  decide +kernel
def t17436 : CertTree := (.branch false t34478 [(1,t34479),(4,t34480),(5,t34481),(7,t34482),(8,t34483)])
theorem t17436_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,3,0,0,5,2] [] [] t17436 = true := by
  dsimp only [t17436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34478_ok,t34479_ok,t34480_ok,t34481_ok,t34482_ok,t34483_ok]
  decide +kernel
def t8128 : CertTree := (.advance 9 11 t17440)
theorem t8128_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,0,6,5,2] [] [] t8128 = true := by
  dsimp only [t8128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17440_ok]
  decide +kernel
def t8127 : CertTree := (.advance 9 11 t17439)
theorem t8127_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,6,0,5,2] [] [] t8127 = true := by
  dsimp only [t8127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17439_ok]
  decide +kernel
def t8126 : CertTree := (.advance 9 11 t17438)
theorem t8126_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,3,0,0,5,2] [] [] t8126 = true := by
  dsimp only [t8126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17438_ok]
  decide +kernel
def t8125 : CertTree := (.advance 9 11 t17437)
theorem t8125_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,3,0,0,5,2] [] [] t8125 = true := by
  dsimp only [t8125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17437_ok]
  decide +kernel
def t8124 : CertTree := (.advance 9 11 t17436)
theorem t8124_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,3,0,0,5,2] [] [] t8124 = true := by
  dsimp only [t8124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17436_ok]
  decide +kernel
def t8123 : CertTree := (.conflictDup 0 2 9 11)
theorem t8123_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,3,0,0,5,2] [] [] t8123 = true := by
  decide +kernel
def t8122 : CertTree := (.dual 48 [(2,p 0x2eb9683934472906962882),(1,p 0x2eb9283913c62905922082),(2,p 0x2eb9083913c62904922082),(3,p 0x2e890838f34529038e1882),(1,p 0x10840d14a50a1082)] [])
theorem t8122_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,3,0,0,5,2] [6] [] t8122 = true := by
  decide +kernel
def t3084 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t3084_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,3,0,0,0,2] [5] [] t3084 = true := by
  decide +kernel
def t3083 : CertTree := (.branch false t8122 [(1,t8123),(2,t8124),(4,t8125),(5,t8126),(7,t8127),(8,t8128)])
theorem t3083_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,3,0,0,5,2] [] [] t3083 = true := by
  dsimp only [t3083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8122_ok,t8123_ok,t8124_ok,t8125_ok,t8126_ok,t8127_ok,t8128_ok]
  decide +kernel
end Pure12L85
