import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202632 : CertTree := (.conflictDup 4 6 8 10)
theorem t202632_ok : checkTreeNode 12 85 15 [1,4,0,6,14,7,2,10,13,8,3] [] [] t202632 = true := by
  decide +kernel
def t202631 : CertTree := (.conflictDup 1 4 8 11)
theorem t202631_ok : checkTreeNode 12 85 15 [1,4,14,6,0,7,2,10,13,8,3] [] [] t202631 = true := by
  decide +kernel
def t202630 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202630_ok : checkTreeNode 12 85 15 [1,4,0,6,0,7,2,10,13,8,3] [14] [] t202630 = true := by
  decide +kernel
def t189189 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t189189_ok : checkTreeNode 12 85 14 [1,4,0,6,0,10,2,7,13,8,3] [] [] t189189 = true := by
  decide +kernel
def t189188 : CertTree := (.conflictDup 3 5 5 8)
theorem t189188_ok : checkTreeNode 12 85 14 [1,4,0,6,13,10,2,7,0,8,3] [] [] t189188 = true := by
  decide +kernel
def t189187 : CertTree := (.conflictDup 2 4 5 8)
theorem t189187_ok : checkTreeNode 12 85 14 [1,4,13,6,0,10,2,7,0,8,3] [] [] t189187 = true := by
  decide +kernel
def t189186 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189186_ok : checkTreeNode 12 85 14 [1,4,0,6,0,10,2,7,0,8,3] [13] [] t189186 = true := by
  decide +kernel
def t189185 : CertTree := (.branch false t202630 [(2,t202631),(4,t202632)])
theorem t189185_ok : checkTreeNode 12 85 14 [1,4,0,6,0,7,2,10,13,8,3] [] [] t189185 = true := by
  dsimp only [t189185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202630_ok,t202631_ok,t202632_ok]
  decide +kernel
def t189184 : CertTree := (.conflictDup 3 5 5 8)
theorem t189184_ok : checkTreeNode 12 85 14 [1,4,0,6,13,7,2,10,0,8,3] [] [] t189184 = true := by
  decide +kernel
def t189183 : CertTree := (.conflictDup 2 4 5 8)
theorem t189183_ok : checkTreeNode 12 85 14 [1,4,13,6,0,7,2,10,0,8,3] [] [] t189183 = true := by
  decide +kernel
def t189182 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t189182_ok : checkTreeNode 12 85 14 [1,4,0,6,0,7,2,10,0,8,3] [13] [] t189182 = true := by
  decide +kernel
def t162657 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t162657_ok : checkTreeNode 12 85 13 [1,4,0,6,0,9,2,12,8,7,3] [] [] t162657 = true := by
  decide +kernel
def t162656 : CertTree := (.conflictDup 3 5 8 11)
theorem t162656_ok : checkTreeNode 12 85 13 [1,4,0,6,12,9,2,0,8,7,3] [] [] t162656 = true := by
  decide +kernel
def t162655 : CertTree := (.conflictDup 2 4 8 11)
theorem t162655_ok : checkTreeNode 12 85 13 [1,4,12,6,0,9,2,0,8,7,3] [] [] t162655 = true := by
  decide +kernel
def t162654 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162654_ok : checkTreeNode 12 85 13 [1,4,0,6,0,9,2,0,8,7,3] [12] [] t162654 = true := by
  decide +kernel
def t162653 : CertTree := (.conflictDup 4 7 8 10)
theorem t162653_ok : checkTreeNode 12 85 13 [1,4,0,6,8,9,2,0,12,7,3] [] [] t162653 = true := by
  decide +kernel
def t162652 : CertTree := (.conflictDup 3 5 6 8)
theorem t162652_ok : checkTreeNode 12 85 13 [1,4,0,6,8,9,2,12,0,7,3] [] [] t162652 = true := by
  decide +kernel
def t162651 : CertTree := (.conflictDup 0 3 4 6)
theorem t162651_ok : checkTreeNode 12 85 13 [1,4,12,6,8,9,2,0,0,7,3] [] [] t162651 = true := by
  decide +kernel
def t162650 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162650_ok : checkTreeNode 12 85 13 [1,4,0,6,8,9,2,0,0,7,3] [12] [] t162650 = true := by
  decide +kernel
def t162649 : CertTree := (.branch false t189186 [(2,t189187),(4,t189188),(8,t189189)])
theorem t162649_ok : checkTreeNode 12 85 13 [1,4,0,6,0,10,2,7,0,8,3] [] [] t162649 = true := by
  dsimp only [t162649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189186_ok,t189187_ok,t189188_ok,t189189_ok]
  decide +kernel
def t162648 : CertTree := (.conflictDup 5 8 8 11)
theorem t162648_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,2,12,10,8,3] [] [] t162648 = true := by
  decide +kernel
def t162647 : CertTree := (.conflictDup 4 7 8 11)
theorem t162647_ok : checkTreeNode 12 85 13 [1,4,0,6,12,7,2,0,10,8,3] [] [] t162647 = true := by
  decide +kernel
def t162646 : CertTree := (.conflictDup 2 4 8 10)
theorem t162646_ok : checkTreeNode 12 85 13 [1,4,12,6,0,7,2,0,10,8,3] [] [] t162646 = true := by
  decide +kernel
def t162645 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162645_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,2,0,10,8,3] [12] [] t162645 = true := by
  decide +kernel
def t162644 : CertTree := (.branch false t189182 [(2,t189183),(4,t189184),(8,t189185)])
theorem t162644_ok : checkTreeNode 12 85 13 [1,4,0,6,0,7,2,10,0,8,3] [] [] t162644 = true := by
  dsimp only [t162644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189182_ok,t189183_ok,t189184_ok,t189185_ok]
  decide +kernel
def t162643 : CertTree := (.conflictDup 3 6 8 11)
theorem t162643_ok : checkTreeNode 12 85 13 [1,4,0,6,10,7,2,0,12,8,3] [] [] t162643 = true := by
  decide +kernel
def t162642 : CertTree := (.dual 15 [(1,p 0x172d2816938b4984a4a3c718838c2)] [])
theorem t162642_ok : checkTreeNode 12 85 13 [1,4,0,6,10,7,2,12,0,8,3] [] [] t162642 = true := by
  decide +kernel
def t162641 : CertTree := (.conflictDup 0 3 4 6)
theorem t162641_ok : checkTreeNode 12 85 13 [1,4,12,6,10,7,2,0,0,8,3] [] [] t162641 = true := by
  decide +kernel
def t162640 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t162640_ok : checkTreeNode 12 85 13 [1,4,0,6,10,7,2,0,0,8,3] [12] [] t162640 = true := by
  decide +kernel
def t124691 : CertTree := (.branch false t162654 [(2,t162655),(4,t162656),(7,t162657)])
theorem t124691_ok : checkTreeNode 12 85 12 [1,4,0,6,0,9,2,0,8,7,3] [] [] t124691 = true := by
  dsimp only [t124691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162654_ok,t162655_ok,t162656_ok,t162657_ok]
  decide +kernel
def t124690 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t124690_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,2,11,9,7,3] [] [] t124690 = true := by
  decide +kernel
def t124689 : CertTree := (.conflictDup 4 6 8 11)
theorem t124689_ok : checkTreeNode 12 85 12 [1,4,0,6,8,11,2,0,9,7,3] [] [] t124689 = true := by
  decide +kernel
def t124688 : CertTree := (.conflictDup 0 3 8 10)
theorem t124688_ok : checkTreeNode 12 85 12 [1,4,11,6,8,0,2,0,9,7,3] [] [] t124688 = true := by
  decide +kernel
def t124687 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124687_ok : checkTreeNode 12 85 12 [1,4,0,6,8,0,2,0,9,7,3] [11] [] t124687 = true := by
  decide +kernel
def t124686 : CertTree := (.branch false t162650 [(2,t162651),(7,t162652),(8,t162653)])
theorem t124686_ok : checkTreeNode 12 85 12 [1,4,0,6,8,9,2,0,0,7,3] [] [] t124686 = true := by
  dsimp only [t124686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162650_ok,t162651_ok,t162652_ok,t162653_ok]
  decide +kernel
def t124685 : CertTree := (.dual 9 [(1,p 0x22394824418820c2),(1,p 0x314a1c318818c2)] [])
theorem t124685_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,2,11,7,9,3] [] [] t124685 = true := by
  decide +kernel
def t124684 : CertTree := (.conflictDup 4 6 8 11)
theorem t124684_ok : checkTreeNode 12 85 12 [1,4,0,6,11,8,2,0,7,9,3] [] [] t124684 = true := by
  decide +kernel
def t124683 : CertTree := (.conflictDup 0 3 8 10)
theorem t124683_ok : checkTreeNode 12 85 12 [1,4,11,6,0,8,2,0,7,9,3] [] [] t124683 = true := by
  decide +kernel
def t124682 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124682_ok : checkTreeNode 12 85 12 [1,4,0,6,0,8,2,0,7,9,3] [11] [] t124682 = true := by
  decide +kernel
def t124681 : CertTree := (.advance 5 7 t162649)
theorem t124681_ok : checkTreeNode 12 85 12 [1,4,0,6,0,10,2,7,0,8,3] [] [] t124681 = true := by
  dsimp only [t124681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162649_ok]
  decide +kernel
def t124680 : CertTree := (.branch false t162645 [(2,t162646),(4,t162647),(7,t162648)])
theorem t124680_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,2,0,10,8,3] [] [] t124680 = true := by
  dsimp only [t124680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162645_ok,t162646_ok,t162647_ok,t162648_ok]
  decide +kernel
def t124679 : CertTree := (.advance 6 8 t162644)
theorem t124679_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,2,10,0,8,3] [] [] t124679 = true := by
  dsimp only [t124679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162644_ok]
  decide +kernel
def t124678 : CertTree := (.branch false t162640 [(2,t162641),(7,t162642),(8,t162643)])
theorem t124678_ok : checkTreeNode 12 85 12 [1,4,0,6,10,7,2,0,0,8,3] [] [] t124678 = true := by
  dsimp only [t124678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162640_ok,t162641_ok,t162642_ok,t162643_ok]
  decide +kernel
def t124677 : CertTree := (.conflictDup 6 8 9 11)
theorem t124677_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,2,11,8,10,3] [] [] t124677 = true := by
  decide +kernel
def t124676 : CertTree := (.conflictDup 4 6 8 10)
theorem t124676_ok : checkTreeNode 12 85 12 [1,4,0,6,11,7,2,0,8,10,3] [] [] t124676 = true := by
  decide +kernel
def t124675 : CertTree := (.conflictDup 1 4 8 11)
theorem t124675_ok : checkTreeNode 12 85 12 [1,4,11,6,0,7,2,0,8,10,3] [] [] t124675 = true := by
  decide +kernel
def t124674 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t124674_ok : checkTreeNode 12 85 12 [1,4,0,6,0,7,2,0,8,10,3] [11] [] t124674 = true := by
  decide +kernel
def t87747 : CertTree := (.advance 5 7 t124691)
theorem t87747_ok : checkTreeNode 12 85 11 [1,4,0,6,0,9,2,0,8,7,3] [] [] t87747 = true := by
  dsimp only [t87747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124691_ok]
  decide +kernel
def t87746 : CertTree := (.branch false t124687 [(2,t124688),(5,t124689),(7,t124690)])
theorem t87746_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,2,0,9,7,3] [] [] t87746 = true := by
  dsimp only [t87746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124687_ok,t124688_ok,t124689_ok,t124690_ok]
  decide +kernel
def t87745 : CertTree := (.advance 5 7 t124686)
theorem t87745_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,2,0,0,7,3] [] [] t87745 = true := by
  dsimp only [t87745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124686_ok]
  decide +kernel
def t87744 : CertTree := (.branch false t124682 [(2,t124683),(4,t124684),(7,t124685)])
theorem t87744_ok : checkTreeNode 12 85 11 [1,4,0,6,0,8,2,0,7,9,3] [] [] t87744 = true := by
  dsimp only [t87744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124682_ok,t124683_ok,t124684_ok,t124685_ok]
  decide +kernel
def t87743 : CertTree := (.conflictDup 6 8 9 11)
theorem t87743_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,2,10,7,9,3] [] [] t87743 = true := by
  decide +kernel
def t87742 : CertTree := (.conflictDup 5 7 9 11)
theorem t87742_ok : checkTreeNode 12 85 11 [1,4,0,6,8,10,2,0,7,9,3] [] [] t87742 = true := by
  decide +kernel
def t87741 : CertTree := (.conflictDup 2 4 8 10)
theorem t87741_ok : checkTreeNode 12 85 11 [1,4,10,6,8,0,2,0,7,9,3] [] [] t87741 = true := by
  decide +kernel
def t87740 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87740_ok : checkTreeNode 12 85 11 [1,4,0,6,8,0,2,0,7,9,3] [10] [] t87740 = true := by
  decide +kernel
def t87739 : CertTree := (.conflictDup 4 6 8 10)
theorem t87739_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,2,0,7,10,3] [] [] t87739 = true := by
  decide +kernel
def t87738 : CertTree := (.conflictDup 4 6 7 9)
theorem t87738_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,2,10,7,0,3] [] [] t87738 = true := by
  decide +kernel
def t87737 : CertTree := (.conflictDup 1 3 3 5)
theorem t87737_ok : checkTreeNode 12 85 11 [1,4,10,6,8,9,2,0,7,0,3] [] [] t87737 = true := by
  decide +kernel
def t87736 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t87736_ok : checkTreeNode 12 85 11 [1,4,0,6,8,9,2,0,7,0,3] [10] [] t87736 = true := by
  decide +kernel
def t87735 : CertTree := (.dual 10003 [(476,p 0x9a239482c418820c2),(953,p 0x89e31482c418820c2)] [])
theorem t87735_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,2,7,10,8,3] [] [] t87735 = true := by
  decide +kernel
def t87734 : CertTree := (.advance 9 11 t124681)
theorem t87734_ok : checkTreeNode 12 85 11 [1,4,0,6,0,10,2,7,0,8,3] [] [] t87734 = true := by
  dsimp only [t87734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124681_ok]
  decide +kernel
def t87733 : CertTree := (.dual 51 [(2,p 0x5cb4a05a4e4c8314418834518828c2),(3,p 0x5cb4a05a4e4c831439882c518828c2),(1,p 0x94a4398c24318818c2)] [])
theorem t87733_ok : checkTreeNode 12 85 11 [1,4,0,6,10,0,2,7,0,8,3] [] [] t87733 = true := by
  decide +kernel
def t87732 : CertTree := (.dual 10002 [(417,p 0x5cb4a05a4e4511ca40a51852882942),(833,p 0xb92940949c8962948),(2083,p 0x94a47962948)] [])
theorem t87732_ok : checkTreeNode 12 85 11 [1,4,10,6,0,0,2,7,0,8,3] [] [] t87732 = true := by
  decide +kernel
def t87731 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t87731_ok : checkTreeNode 12 85 11 [1,4,0,6,0,0,2,7,0,8,3] [10] [] t87731 = true := by
  decide +kernel
def t87730 : CertTree := (.advance 9 11 t124680)
theorem t87730_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,2,0,10,8,3] [] [] t87730 = true := by
  dsimp only [t87730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124680_ok]
  decide +kernel
def t87729 : CertTree := (.advance 9 11 t124679)
theorem t87729_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,2,10,0,8,3] [] [] t87729 = true := by
  dsimp only [t87729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124679_ok]
  decide +kernel
def t87728 : CertTree := (.advance 9 11 t124678)
theorem t87728_ok : checkTreeNode 12 85 11 [1,4,0,6,10,7,2,0,0,8,3] [] [] t87728 = true := by
  dsimp only [t87728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124678_ok]
  decide +kernel
def t87727 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t87727_ok : checkTreeNode 12 85 11 [1,4,10,6,0,7,2,0,0,8,3] [] [] t87727 = true := by
  decide +kernel
def t87726 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87726_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,2,0,0,8,3] [10] [] t87726 = true := by
  decide +kernel
def t87725 : CertTree := (.branch false t124674 [(2,t124675),(4,t124676),(7,t124677)])
theorem t87725_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,2,0,8,10,3] [] [] t87725 = true := by
  dsimp only [t87725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124674_ok,t124675_ok,t124676_ok,t124677_ok]
  decide +kernel
def t87724 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t87724_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,2,10,8,0,3] [] [] t87724 = true := by
  decide +kernel
def t87723 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t87723_ok : checkTreeNode 12 85 11 [1,4,0,6,10,7,2,0,8,0,3] [] [] t87723 = true := by
  decide +kernel
def t87722 : CertTree := (.dual 11 [(1,p 0x2e5a924c941c4a0c3c72902946),(1,p 0x172d49264a0e21061e2948)] [])
theorem t87722_ok : checkTreeNode 12 85 11 [1,4,10,6,0,7,2,0,8,0,3] [] [] t87722 = true := by
  decide +kernel
def t87721 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t87721_ok : checkTreeNode 12 85 11 [1,4,0,6,0,7,2,0,8,0,3] [10] [] t87721 = true := by
  decide +kernel
def t87720 : CertTree := (.dual 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] [])
theorem t87720_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,2,10,9,8,3] [] [] t87720 = true := by
  decide +kernel
def t87719 : CertTree := (.conflictDup 4 6 8 10)
theorem t87719_ok : checkTreeNode 12 85 11 [1,4,0,6,7,10,2,0,9,8,3] [] [] t87719 = true := by
  decide +kernel
def t87718 : CertTree := (.conflictDup 1 4 8 11)
theorem t87718_ok : checkTreeNode 12 85 11 [1,4,10,6,7,0,2,0,9,8,3] [] [] t87718 = true := by
  decide +kernel
def t87717 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87717_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,2,0,9,8,3] [10] [] t87717 = true := by
  decide +kernel
def t87716 : CertTree := (.conflictDup 6 8 9 11)
theorem t87716_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,2,10,8,9,3] [] [] t87716 = true := by
  decide +kernel
def t87715 : CertTree := (.conflictDup 5 7 9 11)
theorem t87715_ok : checkTreeNode 12 85 11 [1,4,0,6,7,10,2,0,8,9,3] [] [] t87715 = true := by
  decide +kernel
def t87714 : CertTree := (.conflictDup 1 4 8 11)
theorem t87714_ok : checkTreeNode 12 85 11 [1,4,10,6,7,0,2,0,8,9,3] [] [] t87714 = true := by
  decide +kernel
def t87713 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87713_ok : checkTreeNode 12 85 11 [1,4,0,6,7,0,2,0,8,9,3] [10] [] t87713 = true := by
  decide +kernel
def t51800 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t51800_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,2,9,8,7,3] [] [] t51800 = true := by
  decide +kernel
def t51799 : CertTree := (.advance 9 11 t87747)
theorem t51799_ok : checkTreeNode 12 85 10 [1,4,0,6,0,9,2,0,8,7,3] [] [] t51799 = true := by
  dsimp only [t51799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87747_ok]
  decide +kernel
def t51798 : CertTree := (.conflictDup 3 5 8 10)
theorem t51798_ok : checkTreeNode 12 85 10 [1,4,0,6,9,0,2,0,8,7,3] [] [] t51798 = true := by
  decide +kernel
def t51797 : CertTree := (.conflictDup 2 4 8 10)
theorem t51797_ok : checkTreeNode 12 85 10 [1,4,9,6,0,0,2,0,8,7,3] [] [] t51797 = true := by
  decide +kernel
def t51796 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51796_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,2,0,8,7,3] [9] [] t51796 = true := by
  decide +kernel
def t51795 : CertTree := (.advance 9 11 t87746)
theorem t51795_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,2,0,9,7,3] [] [] t51795 = true := by
  dsimp only [t51795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87746_ok]
  decide +kernel
def t51794 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t51794_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,2,9,0,7,3] [] [] t51794 = true := by
  decide +kernel
def t51793 : CertTree := (.advance 9 11 t87745)
theorem t51793_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,2,0,0,7,3] [] [] t51793 = true := by
  dsimp only [t51793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87745_ok]
  decide +kernel
def t51792 : CertTree := (.conflictDup 0 3 3 5)
theorem t51792_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,2,0,0,7,3] [] [] t51792 = true := by
  decide +kernel
def t51791 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51791_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,2,0,0,7,3] [9] [] t51791 = true := by
  decide +kernel
def t51790 : CertTree := (.conflictDup 6 8 9 11)
theorem t51790_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,2,9,7,8,3] [] [] t51790 = true := by
  decide +kernel
def t51789 : CertTree := (.conflictDup 5 7 9 11)
theorem t51789_ok : checkTreeNode 12 85 10 [1,4,0,6,0,9,2,0,7,8,3] [] [] t51789 = true := by
  decide +kernel
def t51788 : CertTree := (.conflictDup 3 5 8 10)
theorem t51788_ok : checkTreeNode 12 85 10 [1,4,0,6,9,0,2,0,7,8,3] [] [] t51788 = true := by
  decide +kernel
def t51787 : CertTree := (.conflictDup 2 4 8 10)
theorem t51787_ok : checkTreeNode 12 85 10 [1,4,9,6,0,0,2,0,7,8,3] [] [] t51787 = true := by
  decide +kernel
def t51786 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51786_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,2,0,7,8,3] [9] [] t51786 = true := by
  decide +kernel
def t51785 : CertTree := (.advance 5 7 t87744)
theorem t51785_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,2,0,7,9,3] [] [] t51785 = true := by
  dsimp only [t51785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87744_ok]
  decide +kernel
def t51784 : CertTree := (.dual 8 [(1,p 0x5cb5245a9029471e39482c518820c2),(1,p 0x5294)] [])
theorem t51784_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,2,9,7,0,3] [] [] t51784 = true := by
  decide +kernel
def t51783 : CertTree := (.dual 10005 [(222,p 0xb96a4972d0716830a4144a083c718838c2),(445,p 0xb96a4972d0714830941442083c718838c2),(3555,p 0x5294)] [])
theorem t51783_ok : checkTreeNode 12 85 10 [1,4,0,6,9,8,2,0,7,0,3] [] [] t51783 = true := by
  decide +kernel
def t51782 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t51782_ok : checkTreeNode 12 85 10 [1,4,9,6,0,8,2,0,7,0,3] [] [] t51782 = true := by
  decide +kernel
def t51781 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t51781_ok : checkTreeNode 12 85 10 [1,4,0,6,0,8,2,0,7,0,3] [9] [] t51781 = true := by
  decide +kernel
def t51780 : CertTree := (.branch false t87740 [(2,t87741),(5,t87742),(7,t87743)])
theorem t51780_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,2,0,7,9,3] [] [] t51780 = true := by
  dsimp only [t51780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87740_ok,t87741_ok,t87742_ok,t87743_ok]
  decide +kernel
def t51779 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t51779_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,2,9,7,0,3] [] [] t51779 = true := by
  decide +kernel
def t51778 : CertTree := (.branch false t87736 [(2,t87737),(7,t87738),(9,t87739)])
theorem t51778_ok : checkTreeNode 12 85 10 [1,4,0,6,8,9,2,0,7,0,3] [] [] t51778 = true := by
  dsimp only [t51778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87736_ok,t87737_ok,t87738_ok,t87739_ok]
  decide +kernel
def t51777 : CertTree := (.conflictDup 0 3 3 5)
theorem t51777_ok : checkTreeNode 12 85 10 [1,4,9,6,8,0,2,0,7,0,3] [] [] t51777 = true := by
  decide +kernel
def t51776 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51776_ok : checkTreeNode 12 85 10 [1,4,0,6,8,0,2,0,7,0,3] [9] [] t51776 = true := by
  decide +kernel
def t51775 : CertTree := (.branch false t87731 [(2,t87732),(4,t87733),(5,t87734),(8,t87735)])
theorem t51775_ok : checkTreeNode 12 85 10 [1,4,0,6,0,0,2,7,0,8,3] [] [] t51775 = true := by
  dsimp only [t51775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87731_ok,t87732_ok,t87733_ok,t87734_ok,t87735_ok]
  decide +kernel
def t51774 : CertTree := (.branch false t87726 [(2,t87727),(4,t87728),(7,t87729),(8,t87730)])
theorem t51774_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,2,0,0,8,3] [] [] t51774 = true := by
  dsimp only [t51774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87726_ok,t87727_ok,t87728_ok,t87729_ok,t87730_ok]
  decide +kernel
def t51773 : CertTree := (.branch false t87721 [(2,t87722),(4,t87723),(7,t87724),(9,t87725)])
theorem t51773_ok : checkTreeNode 12 85 10 [1,4,0,6,0,7,2,0,8,0,3] [] [] t51773 = true := by
  dsimp only [t51773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87721_ok,t87722_ok,t87723_ok,t87724_ok,t87725_ok]
  decide +kernel
def t51772 : CertTree := (.branch false t87717 [(2,t87718),(5,t87719),(7,t87720)])
theorem t51772_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,2,0,9,8,3] [] [] t51772 = true := by
  dsimp only [t51772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87717_ok,t87718_ok,t87719_ok,t87720_ok]
  decide +kernel
def t51771 : CertTree := (.conflictDup 6 8 9 11)
theorem t51771_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,2,9,0,8,3] [] [] t51771 = true := by
  decide +kernel
def t51770 : CertTree := (.conflictDup 5 7 9 11)
theorem t51770_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,2,0,0,8,3] [] [] t51770 = true := by
  decide +kernel
def t51769 : CertTree := (.conflictDup 1 3 3 5)
theorem t51769_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,2,0,0,8,3] [] [] t51769 = true := by
  decide +kernel
def t51768 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51768_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,2,0,0,8,3] [9] [] t51768 = true := by
  decide +kernel
def t51767 : CertTree := (.branch false t87713 [(2,t87714),(5,t87715),(7,t87716)])
theorem t51767_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,2,0,8,9,3] [] [] t51767 = true := by
  dsimp only [t51767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87713_ok,t87714_ok,t87715_ok,t87716_ok]
  decide +kernel
def t51766 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e4c8314398834518828c2)] [])
theorem t51766_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,2,9,8,0,3] [] [] t51766 = true := by
  decide +kernel
def t51765 : CertTree := (.dual 10000 [(577,p 0xb96a4972d071683094144a083c718838c2),(192,p 0x172d49264a0e2c418820c2)] [])
theorem t51765_ok : checkTreeNode 12 85 10 [1,4,0,6,7,9,2,0,8,0,3] [] [] t51765 = true := by
  decide +kernel
def t51764 : CertTree := (.conflictDup 1 3 3 5)
theorem t51764_ok : checkTreeNode 12 85 10 [1,4,9,6,7,0,2,0,8,0,3] [] [] t51764 = true := by
  decide +kernel
def t51763 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t51763_ok : checkTreeNode 12 85 10 [1,4,0,6,7,0,2,0,8,0,3] [9] [] t51763 = true := by
  decide +kernel
def t27237 : CertTree := (.branch false t51796 [(2,t51797),(4,t51798),(5,t51799),(7,t51800)])
theorem t27237_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,0,8,7,3] [] [] t27237 = true := by
  dsimp only [t27237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51796_ok,t51797_ok,t51798_ok,t51799_ok,t51800_ok]
  decide +kernel
def t27236 : CertTree := (.conflictDup 6 8 9 11)
theorem t27236_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,8,0,7,3] [] [] t27236 = true := by
  decide +kernel
def t27235 : CertTree := (.conflictDup 5 7 9 11)
theorem t27235_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,2,0,0,7,3] [] [] t27235 = true := by
  decide +kernel
def t27234 : CertTree := (.branch false t51791 [(2,t51792),(5,t51793),(7,t51794),(8,t51795)])
theorem t27234_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,2,0,0,7,3] [] [] t27234 = true := by
  dsimp only [t27234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51791_ok,t51792_ok,t51793_ok,t51794_ok,t51795_ok]
  decide +kernel
def t27233 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t27233_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,2,0,0,7,3] [] [] t27233 = true := by
  decide +kernel
def t27232 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t27232_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,0,0,7,3] [8] [] t27232 = true := by
  decide +kernel
def t27231 : CertTree := (.branch false t51786 [(2,t51787),(4,t51788),(5,t51789),(7,t51790)])
theorem t27231_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,0,7,8,3] [] [] t27231 = true := by
  dsimp only [t27231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51786_ok,t51787_ok,t51788_ok,t51789_ok,t51790_ok]
  decide +kernel
def t27230 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27230_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,8,7,0,3] [] [] t27230 = true := by
  decide +kernel
def t27229 : CertTree := (.branch false t51781 [(2,t51782),(4,t51783),(7,t51784),(9,t51785)])
theorem t27229_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,2,0,7,0,3] [] [] t27229 = true := by
  dsimp only [t27229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51781_ok,t51782_ok,t51783_ok,t51784_ok,t51785_ok]
  decide +kernel
def t27228 : CertTree := (.branch false t51776 [(2,t51777),(5,t51778),(7,t51779),(9,t51780)])
theorem t27228_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,2,0,7,0,3] [] [] t27228 = true := by
  dsimp only [t27228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51776_ok,t51777_ok,t51778_ok,t51779_ok,t51780_ok]
  decide +kernel
def t27227 : CertTree := (.dual 4 [(1,p 0x2e5a924c941c79e2948)] [])
theorem t27227_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,2,0,7,0,3] [] [] t27227 = true := by
  decide +kernel
def t27226 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t27226_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,0,7,0,3] [8] [] t27226 = true := by
  decide +kernel
def t27225 : CertTree := (.advance 6 8 t51775)
theorem t27225_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,7,0,8,3] [] [] t27225 = true := by
  dsimp only [t27225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51775_ok]
  decide +kernel
def t27224 : CertTree := (.dual 10002 [(417,p 0x172d4916a40b51c9a2394834518828c2),(500,p 0x172d4916a40b51c9a239482c418820c2),(333,p 0x172d4916a40b51c89a29482c418820c2)] [])
theorem t27224_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,7,8,0,3] [] [] t27224 = true := by
  decide +kernel
def t27223 : CertTree := (.dual 10002 [(294,p 0x175cb4a05a4e25262241482c518828c2),(294,p 0x175cb4a0524e25262239482c418820c2),(883,p 0xbae4a5025271e314824418820c2),(2058,p 0x5294)] [])
theorem t27223_ok : checkTreeNode 12 85 9 [1,4,0,6,0,8,2,7,0,0,3] [] [] t27223 = true := by
  decide +kernel
def t27222 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27222_ok : checkTreeNode 12 85 9 [1,4,0,6,8,0,2,7,0,0,3] [] [] t27222 = true := by
  decide +kernel
def t27221 : CertTree := (.dual 10000 [(357,p 0x175cb4a05a4e4d11ca40c51852882942),(357,p 0x175cb4a05a4e4d11ca40a51852882942),(715,p 0x2ea92940949c8962948),(1071,p 0x2d4a1a294a)] [])
theorem t27221_ok : checkTreeNode 12 85 9 [1,4,8,6,0,0,2,7,0,0,3] [] [] t27221 = true := by
  decide +kernel
def t27220 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t27220_ok : checkTreeNode 12 85 9 [1,4,0,6,0,0,2,7,0,0,3] [8] [] t27220 = true := by
  decide +kernel
def t27219 : CertTree := (.advance 5 7 t51774)
theorem t27219_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,2,0,0,8,3] [] [] t27219 = true := by
  dsimp only [t27219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51774_ok]
  decide +kernel
def t27218 : CertTree := (.advance 5 7 t51773)
theorem t27218_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,2,0,8,0,3] [] [] t27218 = true := by
  dsimp only [t27218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51773_ok]
  decide +kernel
def t27217 : CertTree := (.dual 10002 [(294,p 0x175cb4a05a4e25262241482c518828c2),(294,p 0x175cb4a0524e25262239482c418820c2),(883,p 0xbae4a5025271e314824418820c2),(2058,p 0x5294)] [])
theorem t27217_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,2,8,0,0,3] [] [] t27217 = true := by
  decide +kernel
def t27216 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27216_ok : checkTreeNode 12 85 9 [1,4,0,6,8,7,2,0,0,0,3] [] [] t27216 = true := by
  decide +kernel
def t27215 : CertTree := (.dual 9998 [(275,p 0x175d72d0716831120a40e51872883942),(688,p 0x2eba64a0e21061a2948),(230,p 0x2eba2420e21061a2948),(779,p 0x175d121071a2948),(230,p 0x5d344841c294a)] [])
theorem t27215_ok : checkTreeNode 12 85 9 [1,4,8,6,0,7,2,0,0,0,3] [] [] t27215 = true := by
  decide +kernel
def t27214 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t27214_ok : checkTreeNode 12 85 9 [1,4,0,6,0,7,2,0,0,0,3] [8] [] t27214 = true := by
  decide +kernel
def t27213 : CertTree := (.branch false t51768 [(2,t51769),(5,t51770),(7,t51771),(8,t51772)])
theorem t27213_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,2,0,0,8,3] [] [] t27213 = true := by
  dsimp only [t27213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51768_ok,t51769_ok,t51770_ok,t51771_ok,t51772_ok]
  decide +kernel
def t27212 : CertTree := (.branch false t51763 [(2,t51764),(5,t51765),(7,t51766),(9,t51767)])
theorem t27212_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,2,0,8,0,3] [] [] t27212 = true := by
  dsimp only [t27212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51763_ok,t51764_ok,t51765_ok,t51766_ok,t51767_ok]
  decide +kernel
def t27211 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t27211_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,2,8,0,0,3] [] [] t27211 = true := by
  decide +kernel
def t27210 : CertTree := (.dual 10006 [(541,p 0x175d72d071683094144a083c718838c2),(270,p 0x5d74c941c420c2c418820c2),(1081,p 0x2a4a52)] [])
theorem t27210_ok : checkTreeNode 12 85 9 [1,4,0,6,7,8,2,0,0,0,3] [] [] t27210 = true := by
  decide +kernel
def t27209 : CertTree := (.conflictDup 0 3 3 5)
theorem t27209_ok : checkTreeNode 12 85 9 [1,4,8,6,7,0,2,0,0,0,3] [] [] t27209 = true := by
  decide +kernel
def t27208 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t27208_ok : checkTreeNode 12 85 9 [1,4,0,6,7,0,2,0,0,0,3] [8] [] t27208 = true := by
  decide +kernel
def t13636 : CertTree := (.branch false t27232 [(2,t27233),(4,t27234),(5,t27235),(7,t27236),(8,t27237)])
theorem t13636_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,2,0,0,7,3] [] [] t13636 = true := by
  dsimp only [t13636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27232_ok,t27233_ok,t27234_ok,t27235_ok,t27236_ok,t27237_ok]
  decide +kernel
def t13635 : CertTree := (.branch false t27226 [(2,t27227),(4,t27228),(5,t27229),(7,t27230),(9,t27231)])
theorem t13635_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,2,0,7,0,3] [] [] t13635 = true := by
  dsimp only [t13635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27226_ok,t27227_ok,t27228_ok,t27229_ok,t27230_ok,t27231_ok]
  decide +kernel
def t13634 : CertTree := (.branch false t27220 [(2,t27221),(4,t27222),(5,t27223),(8,t27224),(9,t27225)])
theorem t13634_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,2,7,0,0,3] [] [] t13634 = true := by
  dsimp only [t13634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27220_ok,t27221_ok,t27222_ok,t27223_ok,t27224_ok,t27225_ok]
  decide +kernel
def t13633 : CertTree := (.branch false t27214 [(2,t27215),(4,t27216),(7,t27217),(8,t27218),(9,t27219)])
theorem t13633_ok : checkTreeNode 12 85 8 [1,4,0,6,0,7,2,0,0,0,3] [] [] t13633 = true := by
  dsimp only [t13633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27214_ok,t27215_ok,t27216_ok,t27217_ok,t27218_ok,t27219_ok]
  decide +kernel
def t13632 : CertTree := (.branch false t27208 [(2,t27209),(5,t27210),(7,t27211),(8,t27212),(9,t27213)])
theorem t13632_ok : checkTreeNode 12 85 8 [1,4,0,6,7,0,2,0,0,0,3] [] [] t13632 = true := by
  dsimp only [t13632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27208_ok,t27209_ok,t27210_ok,t27211_ok,t27212_ok,t27213_ok]
  decide +kernel
def t13631 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t13631_ok : checkTreeNode 12 85 8 [1,4,7,6,0,0,2,0,0,0,3] [] [] t13631 = true := by
  decide +kernel
def t13630 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t13630_ok : checkTreeNode 12 85 8 [1,4,0,6,0,0,2,0,0,0,3] [7] [] t13630 = true := by
  decide +kernel
def t6154 : CertTree := (.branch false t13630 [(2,t13631),(4,t13632),(5,t13633),(7,t13634),(8,t13635),(9,t13636)])
theorem t6154_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,2,0,0,0,3] [] [] t6154 = true := by
  dsimp only [t6154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13630_ok,t13631_ok,t13632_ok,t13633_ok,t13634_ok,t13635_ok,t13636_ok]
  decide +kernel
end Pure12L85
