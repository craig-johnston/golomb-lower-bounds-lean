import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210012 : CertTree := (.conflictDup 1 4 8 11)
theorem t210012_ok : checkTreeNode 12 85 16 [3,1,10,12,5,13,7,9,15,6,2] [] [] t210012 = true := by
  decide +kernel
def t210011 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210011_ok : checkTreeNode 12 85 16 [3,1,10,12,5,13,7,9,0,6,2] [15] [] t210011 = true := by
  decide +kernel
def t210010 : CertTree := (.conflictDup 1 3 8 10)
theorem t210010_ok : checkTreeNode 12 85 16 [3,1,15,7,5,9,11,13,10,6,2] [] [] t210010 = true := by
  decide +kernel
def t210009 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210009_ok : checkTreeNode 12 85 16 [3,1,0,7,5,9,11,13,10,6,2] [15] [] t210009 = true := by
  decide +kernel
def t207275 : CertTree := (.branch false t210011 [(8,t210012)])
theorem t207275_ok : checkTreeNode 12 85 15 [3,1,10,12,5,13,7,9,0,6,2] [] [] t207275 = true := by
  dsimp only [t207275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210011_ok,t210012_ok]
  decide +kernel
def t207274 : CertTree := (.branch false t210009 [(2,t210010)])
theorem t207274_ok : checkTreeNode 12 85 15 [3,1,0,7,5,9,11,13,10,6,2] [] [] t207274 = true := by
  dsimp only [t207274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210009_ok,t210010_ok]
  decide +kernel
def t199748 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t199748_ok : checkTreeNode 12 85 14 [3,1,10,0,5,13,7,12,9,6,2] [] [] t199748 = true := by
  decide +kernel
def t199747 : CertTree := (.conflictDup 1 5 7 11)
theorem t199747_ok : checkTreeNode 12 85 14 [3,1,10,13,5,0,7,12,9,6,2] [] [] t199747 = true := by
  decide +kernel
def t199746 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199746_ok : checkTreeNode 12 85 14 [3,1,10,0,5,0,7,12,9,6,2] [13] [] t199746 = true := by
  decide +kernel
def t199745 : CertTree := (.conflictDup 5 7 8 11)
theorem t199745_ok : checkTreeNode 12 85 14 [3,1,10,0,5,13,7,9,12,6,2] [] [] t199745 = true := by
  decide +kernel
def t199744 : CertTree := (.conflictDup 3 5 8 10)
theorem t199744_ok : checkTreeNode 12 85 14 [3,1,10,13,5,0,7,9,12,6,2] [] [] t199744 = true := by
  decide +kernel
def t199743 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t199743_ok : checkTreeNode 12 85 14 [3,1,10,0,5,0,7,9,12,6,2] [13] [] t199743 = true := by
  decide +kernel
def t199742 : CertTree := (.conflictDup 5 7 8 10)
theorem t199742_ok : checkTreeNode 12 85 14 [3,1,10,0,5,12,7,9,13,6,2] [] [] t199742 = true := by
  decide +kernel
def t199741 : CertTree := (.conflictDup 2 5 5 8)
theorem t199741_ok : checkTreeNode 12 85 14 [3,1,10,13,5,12,7,9,0,6,2] [] [] t199741 = true := by
  decide +kernel
def t199740 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t199740_ok : checkTreeNode 12 85 14 [3,1,10,0,5,12,7,9,0,6,2] [13] [] t199740 = true := by
  decide +kernel
def t199739 : CertTree := (.conflictDup 1 5 7 10)
theorem t199739_ok : checkTreeNode 12 85 14 [3,1,10,12,5,0,7,9,13,6,2] [] [] t199739 = true := by
  decide +kernel
def t199738 : CertTree := (.advance 0 3 t207275)
theorem t199738_ok : checkTreeNode 12 85 14 [3,1,10,12,5,13,7,9,0,6,2] [] [] t199738 = true := by
  dsimp only [t199738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207275_ok]
  decide +kernel
def t199737 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t199737_ok : checkTreeNode 12 85 14 [3,1,10,12,5,0,7,9,0,6,2] [13] [] t199737 = true := by
  decide +kernel
def t199736 : CertTree := (.conflictDup 1 4 8 11)
theorem t199736_ok : checkTreeNode 12 85 14 [3,1,11,9,5,0,7,10,13,6,2] [] [] t199736 = true := by
  decide +kernel
def t199735 : CertTree := (.conflictDup 2 4 5 7)
theorem t199735_ok : checkTreeNode 12 85 14 [3,1,11,9,5,13,7,10,0,6,2] [] [] t199735 = true := by
  decide +kernel
def t199734 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t199734_ok : checkTreeNode 12 85 14 [3,1,11,9,5,0,7,10,0,6,2] [13] [] t199734 = true := by
  decide +kernel
def t199733 : CertTree := (.conflictDup 3 6 7 10)
theorem t199733_ok : checkTreeNode 12 85 14 [3,1,0,13,5,7,11,10,9,6,2] [] [] t199733 = true := by
  decide +kernel
def t199732 : CertTree := (.conflictDup 0 3 8 11)
theorem t199732_ok : checkTreeNode 12 85 14 [3,1,13,0,5,7,11,10,9,6,2] [] [] t199732 = true := by
  decide +kernel
def t199731 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199731_ok : checkTreeNode 12 85 14 [3,1,0,0,5,7,11,10,9,6,2] [13] [] t199731 = true := by
  decide +kernel
def t199730 : CertTree := (.conflictDup 4 7 7 10)
theorem t199730_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,13,10,9,6,2] [] [] t199730 = true := by
  decide +kernel
def t199729 : CertTree := (.conflictDup 0 3 8 11)
theorem t199729_ok : checkTreeNode 12 85 14 [3,1,13,11,5,7,0,10,9,6,2] [] [] t199729 = true := by
  decide +kernel
def t199728 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199728_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,0,10,9,6,2] [13] [] t199728 = true := by
  decide +kernel
def t199727 : CertTree := (.conflictDup 6 8 8 10)
theorem t199727_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,10,9,13,6,2] [] [] t199727 = true := by
  decide +kernel
def t199726 : CertTree := (.conflictDup 0 3 5 7)
theorem t199726_ok : checkTreeNode 12 85 14 [3,1,13,11,5,7,10,9,0,6,2] [] [] t199726 = true := by
  decide +kernel
def t199725 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199725_ok : checkTreeNode 12 85 14 [3,1,0,11,5,7,10,9,0,6,2] [13] [] t199725 = true := by
  decide +kernel
def t199724 : CertTree := (.conflictDup 5 7 7 9)
theorem t199724_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,13,9,11,6,2] [] [] t199724 = true := by
  decide +kernel
def t199723 : CertTree := (.conflictDup 0 3 8 10)
theorem t199723_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,0,9,11,6,2] [] [] t199723 = true := by
  decide +kernel
def t199722 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199722_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,0,9,11,6,2] [13] [] t199722 = true := by
  decide +kernel
def t199721 : CertTree := (.conflictDup 3 6 7 9)
theorem t199721_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,11,9,13,6,2] [] [] t199721 = true := by
  decide +kernel
def t199720 : CertTree := (.conflictDup 0 4 5 8)
theorem t199720_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,11,9,0,6,2] [] [] t199720 = true := by
  decide +kernel
def t199719 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199719_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,11,9,0,6,2] [13] [] t199719 = true := by
  decide +kernel
def t199718 : CertTree := (.conflictDup 3 6 6 8)
theorem t199718_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,9,13,11,6,2] [] [] t199718 = true := by
  decide +kernel
def t199717 : CertTree := (.conflictDup 0 3 8 10)
theorem t199717_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,9,0,11,6,2] [] [] t199717 = true := by
  decide +kernel
def t199716 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199716_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,9,0,11,6,2] [13] [] t199716 = true := by
  decide +kernel
def t199715 : CertTree := (.conflictDup 4 7 8 11)
theorem t199715_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,9,11,13,6,2] [] [] t199715 = true := by
  decide +kernel
def t199714 : CertTree := (.conflictDup 0 4 5 8)
theorem t199714_ok : checkTreeNode 12 85 14 [3,1,13,10,5,7,9,11,0,6,2] [] [] t199714 = true := by
  decide +kernel
def t199713 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199713_ok : checkTreeNode 12 85 14 [3,1,0,10,5,7,9,11,0,6,2] [13] [] t199713 = true := by
  decide +kernel
def t199712 : CertTree := (.conflictDup 3 6 7 10)
theorem t199712_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,11,10,9,6,2] [] [] t199712 = true := by
  decide +kernel
def t199711 : CertTree := (.conflictDup 0 3 8 11)
theorem t199711_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,11,10,9,6,2] [] [] t199711 = true := by
  decide +kernel
def t199710 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199710_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,11,10,9,6,2] [13] [] t199710 = true := by
  decide +kernel
def t199709 : CertTree := (.conflictDup 3 6 6 8)
theorem t199709_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,13,10,9,6,2] [] [] t199709 = true := by
  decide +kernel
def t199708 : CertTree := (.conflictDup 0 3 8 11)
theorem t199708_ok : checkTreeNode 12 85 14 [3,1,13,7,5,11,0,10,9,6,2] [] [] t199708 = true := by
  decide +kernel
def t199707 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199707_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,0,10,9,6,2] [13] [] t199707 = true := by
  decide +kernel
def t199706 : CertTree := (.conflictDup 4 7 7 11)
theorem t199706_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,10,11,9,6,2] [] [] t199706 = true := by
  decide +kernel
def t199705 : CertTree := (.conflictDup 0 3 8 11)
theorem t199705_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,10,11,9,6,2] [] [] t199705 = true := by
  decide +kernel
def t199704 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199704_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,10,11,9,6,2] [13] [] t199704 = true := by
  decide +kernel
def t199703 : CertTree := (.conflictDup 3 6 6 8)
theorem t199703_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,10,13,9,6,2] [] [] t199703 = true := by
  decide +kernel
def t199702 : CertTree := (.conflictDup 0 3 8 11)
theorem t199702_ok : checkTreeNode 12 85 14 [3,1,13,7,5,11,10,0,9,6,2] [] [] t199702 = true := by
  decide +kernel
def t199701 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199701_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,10,0,9,6,2] [13] [] t199701 = true := by
  decide +kernel
def t199700 : CertTree := (.conflictDup 4 6 8 11)
theorem t199700_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,11,9,10,6,2] [] [] t199700 = true := by
  decide +kernel
def t199699 : CertTree := (.conflictDup 2 5 7 10)
theorem t199699_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,11,9,10,6,2] [] [] t199699 = true := by
  decide +kernel
def t199698 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199698_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,11,9,10,6,2] [13] [] t199698 = true := by
  decide +kernel
def t199697 : CertTree := (.conflictDup 5 7 8 11)
theorem t199697_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,10,9,13,6,2] [] [] t199697 = true := by
  decide +kernel
def t199696 : CertTree := (.conflictDup 1 4 5 7)
theorem t199696_ok : checkTreeNode 12 85 14 [3,1,13,7,5,11,10,9,0,6,2] [] [] t199696 = true := by
  decide +kernel
def t199695 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199695_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,10,9,0,6,2] [13] [] t199695 = true := by
  decide +kernel
def t199694 : CertTree := (.conflictDup 4 7 7 11)
theorem t199694_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,13,9,11,6,2] [] [] t199694 = true := by
  decide +kernel
def t199693 : CertTree := (.conflictDup 0 3 8 10)
theorem t199693_ok : checkTreeNode 12 85 14 [3,1,13,7,5,10,0,9,11,6,2] [] [] t199693 = true := by
  decide +kernel
def t199692 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199692_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,0,9,11,6,2] [13] [] t199692 = true := by
  decide +kernel
def t199691 : CertTree := (.conflictDup 5 7 8 11)
theorem t199691_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,11,9,13,6,2] [] [] t199691 = true := by
  decide +kernel
def t199690 : CertTree := (.conflictDup 2 4 6 8)
theorem t199690_ok : checkTreeNode 12 85 14 [3,1,13,7,5,10,11,9,0,6,2] [] [] t199690 = true := by
  decide +kernel
def t199689 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199689_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,11,9,0,6,2] [13] [] t199689 = true := by
  decide +kernel
def t199688 : CertTree := (.conflictDup 4 6 8 11)
theorem t199688_ok : checkTreeNode 12 85 14 [3,1,0,7,5,13,9,11,10,6,2] [] [] t199688 = true := by
  decide +kernel
def t199687 : CertTree := (.conflictDup 0 5 7 11)
theorem t199687_ok : checkTreeNode 12 85 14 [3,1,13,7,5,0,9,11,10,6,2] [] [] t199687 = true := by
  decide +kernel
def t199686 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t199686_ok : checkTreeNode 12 85 14 [3,1,0,7,5,0,9,11,10,6,2] [13] [] t199686 = true := by
  decide +kernel
def t199685 : CertTree := (.conflictDup 6 8 8 10)
theorem t199685_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,9,10,13,6,2] [] [] t199685 = true := by
  decide +kernel
def t199684 : CertTree := (.conflictDup 2 4 5 7)
theorem t199684_ok : checkTreeNode 12 85 14 [3,1,13,7,5,11,9,10,0,6,2] [] [] t199684 = true := by
  decide +kernel
def t199683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199683_ok : checkTreeNode 12 85 14 [3,1,0,7,5,11,9,10,0,6,2] [13] [] t199683 = true := by
  decide +kernel
def t199682 : CertTree := (.conflictDup 5 7 8 10)
theorem t199682_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,9,11,13,6,2] [] [] t199682 = true := by
  decide +kernel
def t199681 : CertTree := (.conflictDup 2 4 6 8)
theorem t199681_ok : checkTreeNode 12 85 14 [3,1,13,7,5,10,9,11,0,6,2] [] [] t199681 = true := by
  decide +kernel
def t199680 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199680_ok : checkTreeNode 12 85 14 [3,1,0,7,5,10,9,11,0,6,2] [13] [] t199680 = true := by
  decide +kernel
def t199679 : CertTree := (.advance 4 6 t207274)
theorem t199679_ok : checkTreeNode 12 85 14 [3,1,0,7,5,9,11,13,10,6,2] [] [] t199679 = true := by
  dsimp only [t199679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207274_ok]
  decide +kernel
def t199678 : CertTree := (.conflictDup 2 4 5 7)
theorem t199678_ok : checkTreeNode 12 85 14 [3,1,13,7,5,9,11,0,10,6,2] [] [] t199678 = true := by
  decide +kernel
def t199677 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199677_ok : checkTreeNode 12 85 14 [3,1,0,7,5,9,11,0,10,6,2] [13] [] t199677 = true := by
  decide +kernel
def t182434 : CertTree := (.branch false t199746 [(3,t199747),(5,t199748)])
theorem t182434_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,7,12,9,6,2] [] [] t182434 = true := by
  dsimp only [t182434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199746_ok,t199747_ok,t199748_ok]
  decide +kernel
def t182433 : CertTree := (.conflictDup 4 6 8 11)
theorem t182433_ok : checkTreeNode 12 85 13 [3,1,10,0,5,12,7,0,9,6,2] [] [] t182433 = true := by
  decide +kernel
def t182432 : CertTree := (.conflictDup 3 5 8 11)
theorem t182432_ok : checkTreeNode 12 85 13 [3,1,10,12,5,0,7,0,9,6,2] [] [] t182432 = true := by
  decide +kernel
def t182431 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t182431_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,7,0,9,6,2] [12] [] t182431 = true := by
  decide +kernel
def t182430 : CertTree := (.conflictDup 5 7 8 11)
theorem t182430_ok : checkTreeNode 12 85 13 [3,1,0,10,5,12,7,9,11,6,2] [] [] t182430 = true := by
  decide +kernel
def t182429 : CertTree := (.conflictDup 1 5 7 11)
theorem t182429_ok : checkTreeNode 12 85 13 [3,1,12,10,5,0,7,9,11,6,2] [] [] t182429 = true := by
  decide +kernel
def t182428 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182428_ok : checkTreeNode 12 85 13 [3,1,0,10,5,0,7,9,11,6,2] [12] [] t182428 = true := by
  decide +kernel
def t182427 : CertTree := (.branch false t199743 [(3,t199744),(5,t199745)])
theorem t182427_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,7,9,12,6,2] [] [] t182427 = true := by
  dsimp only [t182427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199743_ok,t199744_ok,t199745_ok]
  decide +kernel
def t182426 : CertTree := (.branch false t199740 [(3,t199741),(8,t199742)])
theorem t182426_ok : checkTreeNode 12 85 13 [3,1,10,0,5,12,7,9,0,6,2] [] [] t182426 = true := by
  dsimp only [t182426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199740_ok,t199741_ok,t199742_ok]
  decide +kernel
def t182425 : CertTree := (.branch false t199737 [(5,t199738),(8,t199739)])
theorem t182425_ok : checkTreeNode 12 85 13 [3,1,10,12,5,0,7,9,0,6,2] [] [] t182425 = true := by
  dsimp only [t182425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199737_ok,t199738_ok,t199739_ok]
  decide +kernel
def t182424 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t182424_ok : checkTreeNode 12 85 13 [3,1,10,0,5,0,7,9,0,6,2] [12] [] t182424 = true := by
  decide +kernel
def t182423 : CertTree := (.conflictDup 6 8 8 11)
theorem t182423_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,12,11,6,2] [] [] t182423 = true := by
  decide +kernel
def t182422 : CertTree := (.conflictDup 0 3 5 7)
theorem t182422_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,7,0,11,6,2] [] [] t182422 = true := by
  decide +kernel
def t182421 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182421_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,0,11,6,2] [12] [] t182421 = true := by
  decide +kernel
def t182420 : CertTree := (.conflictDup 6 8 8 10)
theorem t182420_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,11,12,6,2] [] [] t182420 = true := by
  decide +kernel
def t182419 : CertTree := (.conflictDup 2 5 5 8)
theorem t182419_ok : checkTreeNode 12 85 13 [3,1,12,10,5,9,7,11,0,6,2] [] [] t182419 = true := by
  decide +kernel
def t182418 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182418_ok : checkTreeNode 12 85 13 [3,1,0,10,5,9,7,11,0,6,2] [12] [] t182418 = true := by
  decide +kernel
def t182417 : CertTree := (.conflictDup 5 7 8 10)
theorem t182417_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,7,10,12,6,2] [] [] t182417 = true := by
  decide +kernel
def t182416 : CertTree := (.conflictDup 0 3 4 6)
theorem t182416_ok : checkTreeNode 12 85 13 [3,1,12,9,5,11,7,10,0,6,2] [] [] t182416 = true := by
  decide +kernel
def t182415 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182415_ok : checkTreeNode 12 85 13 [3,1,0,9,5,11,7,10,0,6,2] [12] [] t182415 = true := by
  decide +kernel
def t182414 : CertTree := (.branch false t199734 [(5,t199735),(8,t199736)])
theorem t182414_ok : checkTreeNode 12 85 13 [3,1,11,9,5,0,7,10,0,6,2] [] [] t182414 = true := by
  dsimp only [t182414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199734_ok,t199735_ok,t199736_ok]
  decide +kernel
def t182413 : CertTree := (.conflictDup 6 8 8 10)
theorem t182413_ok : checkTreeNode 12 85 13 [3,1,0,9,5,10,7,11,12,6,2] [] [] t182413 = true := by
  decide +kernel
def t182412 : CertTree := (.conflictDup 1 4 4 7)
theorem t182412_ok : checkTreeNode 12 85 13 [3,1,12,9,5,10,7,11,0,6,2] [] [] t182412 = true := by
  decide +kernel
def t182411 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182411_ok : checkTreeNode 12 85 13 [3,1,0,9,5,10,7,11,0,6,2] [12] [] t182411 = true := by
  decide +kernel
def t182410 : CertTree := (.branch false t199731 [(2,t199732),(3,t199733)])
theorem t182410_ok : checkTreeNode 12 85 13 [3,1,0,0,5,7,11,10,9,6,2] [] [] t182410 = true := by
  dsimp only [t182410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199731_ok,t199732_ok,t199733_ok]
  decide +kernel
def t182409 : CertTree := (.branch false t199728 [(2,t199729),(6,t199730)])
theorem t182409_ok : checkTreeNode 12 85 13 [3,1,0,11,5,7,0,10,9,6,2] [] [] t182409 = true := by
  dsimp only [t182409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199728_ok,t199729_ok,t199730_ok]
  decide +kernel
def t182408 : CertTree := (.branch false t199725 [(2,t199726),(8,t199727)])
theorem t182408_ok : checkTreeNode 12 85 13 [3,1,0,11,5,7,10,9,0,6,2] [] [] t182408 = true := by
  dsimp only [t182408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199725_ok,t199726_ok,t199727_ok]
  decide +kernel
def t182407 : CertTree := (.branch false t199722 [(2,t199723),(6,t199724)])
theorem t182407_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,0,9,11,6,2] [] [] t182407 = true := by
  dsimp only [t182407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199722_ok,t199723_ok,t199724_ok]
  decide +kernel
def t182406 : CertTree := (.branch false t199719 [(2,t199720),(8,t199721)])
theorem t182406_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,11,9,0,6,2] [] [] t182406 = true := by
  dsimp only [t182406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199719_ok,t199720_ok,t199721_ok]
  decide +kernel
def t182405 : CertTree := (.branch false t199716 [(2,t199717),(7,t199718)])
theorem t182405_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,9,0,11,6,2] [] [] t182405 = true := by
  dsimp only [t182405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199716_ok,t199717_ok,t199718_ok]
  decide +kernel
def t182404 : CertTree := (.branch false t199713 [(2,t199714),(8,t199715)])
theorem t182404_ok : checkTreeNode 12 85 13 [3,1,0,10,5,7,9,11,0,6,2] [] [] t182404 = true := by
  dsimp only [t182404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199713_ok,t199714_ok,t199715_ok]
  decide +kernel
def t182403 : CertTree := (.branch false t199710 [(2,t199711),(5,t199712)])
theorem t182403_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,11,10,9,6,2] [] [] t182403 = true := by
  dsimp only [t182403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199710_ok,t199711_ok,t199712_ok]
  decide +kernel
def t182402 : CertTree := (.branch false t199707 [(2,t199708),(6,t199709)])
theorem t182402_ok : checkTreeNode 12 85 13 [3,1,0,7,5,11,0,10,9,6,2] [] [] t182402 = true := by
  dsimp only [t182402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199707_ok,t199708_ok,t199709_ok]
  decide +kernel
def t182401 : CertTree := (.branch false t199704 [(2,t199705),(5,t199706)])
theorem t182401_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,10,11,9,6,2] [] [] t182401 = true := by
  dsimp only [t182401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199704_ok,t199705_ok,t199706_ok]
  decide +kernel
def t182400 : CertTree := (.branch false t199701 [(2,t199702),(7,t199703)])
theorem t182400_ok : checkTreeNode 12 85 13 [3,1,0,7,5,11,10,0,9,6,2] [] [] t182400 = true := by
  dsimp only [t182400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199701_ok,t199702_ok,t199703_ok]
  decide +kernel
def t182399 : CertTree := (.branch false t199698 [(2,t199699),(5,t199700)])
theorem t182399_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,11,9,10,6,2] [] [] t182399 = true := by
  dsimp only [t182399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199698_ok,t199699_ok,t199700_ok]
  decide +kernel
def t182398 : CertTree := (.branch false t199695 [(2,t199696),(8,t199697)])
theorem t182398_ok : checkTreeNode 12 85 13 [3,1,0,7,5,11,10,9,0,6,2] [] [] t182398 = true := by
  dsimp only [t182398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199695_ok,t199696_ok,t199697_ok]
  decide +kernel
def t182397 : CertTree := (.branch false t199692 [(2,t199693),(6,t199694)])
theorem t182397_ok : checkTreeNode 12 85 13 [3,1,0,7,5,10,0,9,11,6,2] [] [] t182397 = true := by
  dsimp only [t182397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199692_ok,t199693_ok,t199694_ok]
  decide +kernel
def t182396 : CertTree := (.branch false t199689 [(2,t199690),(8,t199691)])
theorem t182396_ok : checkTreeNode 12 85 13 [3,1,0,7,5,10,11,9,0,6,2] [] [] t182396 = true := by
  dsimp only [t182396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199689_ok,t199690_ok,t199691_ok]
  decide +kernel
def t182395 : CertTree := (.branch false t199686 [(2,t199687),(5,t199688)])
theorem t182395_ok : checkTreeNode 12 85 13 [3,1,0,7,5,0,9,11,10,6,2] [] [] t182395 = true := by
  dsimp only [t182395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199686_ok,t199687_ok,t199688_ok]
  decide +kernel
def t182394 : CertTree := (.branch false t199683 [(2,t199684),(8,t199685)])
theorem t182394_ok : checkTreeNode 12 85 13 [3,1,0,7,5,11,9,10,0,6,2] [] [] t182394 = true := by
  dsimp only [t182394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199683_ok,t199684_ok,t199685_ok]
  decide +kernel
def t182393 : CertTree := (.branch false t199680 [(2,t199681),(8,t199682)])
theorem t182393_ok : checkTreeNode 12 85 13 [3,1,0,7,5,10,9,11,0,6,2] [] [] t182393 = true := by
  dsimp only [t182393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199680_ok,t199681_ok,t199682_ok]
  decide +kernel
def t182392 : CertTree := (.branch false t199677 [(2,t199678),(7,t199679)])
theorem t182392_ok : checkTreeNode 12 85 13 [3,1,0,7,5,9,11,0,10,6,2] [] [] t182392 = true := by
  dsimp only [t182392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199677_ok,t199678_ok,t199679_ok]
  decide +kernel
def t152144 : CertTree := (.branch false t182431 [(3,t182432),(5,t182433),(7,t182434)])
theorem t152144_ok : checkTreeNode 12 85 12 [3,1,10,0,5,0,7,0,9,6,2] [] [] t152144 = true := by
  dsimp only [t152144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182431_ok,t182432_ok,t182433_ok,t182434_ok]
  decide +kernel
def t152143 : CertTree := (.conflictDup 5 7 8 10)
theorem t152143_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,7,9,11,6,2] [] [] t152143 = true := by
  decide +kernel
def t152142 : CertTree := (.conflictDup 3 5 6 8)
theorem t152142_ok : checkTreeNode 12 85 12 [3,1,0,11,5,10,7,9,0,6,2] [] [] t152142 = true := by
  decide +kernel
def t152141 : CertTree := (.conflictDup 0 3 4 6)
theorem t152141_ok : checkTreeNode 12 85 12 [3,1,11,0,5,10,7,9,0,6,2] [] [] t152141 = true := by
  decide +kernel
def t152140 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152140_ok : checkTreeNode 12 85 12 [3,1,0,0,5,10,7,9,0,6,2] [11] [] t152140 = true := by
  decide +kernel
def t152139 : CertTree := (.branch false t182428 [(2,t182429),(5,t182430)])
theorem t152139_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,7,9,11,6,2] [] [] t152139 = true := by
  dsimp only [t152139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182428_ok,t182429_ok,t182430_ok]
  decide +kernel
def t152138 : CertTree := (.conflictDup 4 6 6 8)
theorem t152138_ok : checkTreeNode 12 85 12 [3,1,0,10,5,11,7,9,0,6,2] [] [] t152138 = true := by
  decide +kernel
def t152137 : CertTree := (.conflictDup 0 3 3 5)
theorem t152137_ok : checkTreeNode 12 85 12 [3,1,11,10,5,0,7,9,0,6,2] [] [] t152137 = true := by
  decide +kernel
def t152136 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152136_ok : checkTreeNode 12 85 12 [3,1,0,10,5,0,7,9,0,6,2] [11] [] t152136 = true := by
  decide +kernel
def t152135 : CertTree := (.branch false t182424 [(3,t182425),(5,t182426),(8,t182427)])
theorem t152135_ok : checkTreeNode 12 85 12 [3,1,10,0,5,0,7,9,0,6,2] [] [] t152135 = true := by
  dsimp only [t152135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182424_ok,t182425_ok,t182426_ok,t182427_ok]
  decide +kernel
def t152134 : CertTree := (.conflictDup 6 8 8 10)
theorem t152134_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,7,10,11,6,2] [] [] t152134 = true := by
  decide +kernel
def t152133 : CertTree := (.conflictDup 3 5 5 7)
theorem t152133_ok : checkTreeNode 12 85 12 [3,1,0,11,5,9,7,10,0,6,2] [] [] t152133 = true := by
  decide +kernel
def t152132 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t152132_ok : checkTreeNode 12 85 12 [3,1,11,0,5,9,7,10,0,6,2] [] [] t152132 = true := by
  decide +kernel
def t152131 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152131_ok : checkTreeNode 12 85 12 [3,1,0,0,5,9,7,10,0,6,2] [11] [] t152131 = true := by
  decide +kernel
def t152130 : CertTree := (.branch false t182421 [(2,t182422),(7,t182423)])
theorem t152130_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,7,0,11,6,2] [] [] t152130 = true := by
  dsimp only [t152130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182421_ok,t182422_ok,t182423_ok]
  decide +kernel
def t152129 : CertTree := (.branch false t182418 [(2,t182419),(8,t182420)])
theorem t152129_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,7,11,0,6,2] [] [] t152129 = true := by
  dsimp only [t152129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182418_ok,t182419_ok,t182420_ok]
  decide +kernel
def t152128 : CertTree := (.conflictDup 2 4 4 7)
theorem t152128_ok : checkTreeNode 12 85 12 [3,1,11,10,5,9,7,0,0,6,2] [] [] t152128 = true := by
  decide +kernel
def t152127 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152127_ok : checkTreeNode 12 85 12 [3,1,0,10,5,9,7,0,0,6,2] [11] [] t152127 = true := by
  decide +kernel
def t152126 : CertTree := (.conflictDup 6 8 8 11)
theorem t152126_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,7,11,10,6,2] [] [] t152126 = true := by
  decide +kernel
def t152125 : CertTree := (.conflictDup 5 7 8 11)
theorem t152125_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,7,0,10,6,2] [] [] t152125 = true := by
  decide +kernel
def t152124 : CertTree := (.dual 8 [(1,p 0x2e4a0e3c73143188),(1,p 0x25081e318a)] [])
theorem t152124_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,7,0,10,6,2] [] [] t152124 = true := by
  decide +kernel
def t152123 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152123_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,7,0,10,6,2] [11] [] t152123 = true := by
  decide +kernel
def t152122 : CertTree := (.conflictDup 6 8 8 10)
theorem t152122_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,7,10,11,6,2] [] [] t152122 = true := by
  decide +kernel
def t152121 : CertTree := (.branch false t182415 [(2,t182416),(8,t182417)])
theorem t152121_ok : checkTreeNode 12 85 12 [3,1,0,9,5,11,7,10,0,6,2] [] [] t152121 = true := by
  dsimp only [t152121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182415_ok,t182416_ok,t182417_ok]
  decide +kernel
def t152120 : CertTree := (.advance 1 3 t182414)
theorem t152120_ok : checkTreeNode 12 85 12 [3,1,11,9,5,0,7,10,0,6,2] [] [] t152120 = true := by
  dsimp only [t152120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182414_ok]
  decide +kernel
def t152119 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152119_ok : checkTreeNode 12 85 12 [3,1,0,9,5,0,7,10,0,6,2] [11] [] t152119 = true := by
  decide +kernel
def t152118 : CertTree := (.conflictDup 5 7 8 10)
theorem t152118_ok : checkTreeNode 12 85 12 [3,1,0,9,5,10,7,0,11,6,2] [] [] t152118 = true := by
  decide +kernel
def t152117 : CertTree := (.branch false t182411 [(2,t182412),(8,t182413)])
theorem t152117_ok : checkTreeNode 12 85 12 [3,1,0,9,5,10,7,11,0,6,2] [] [] t152117 = true := by
  dsimp only [t152117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182411_ok,t182412_ok,t182413_ok]
  decide +kernel
def t152116 : CertTree := (.conflictDup 0 3 4 6)
theorem t152116_ok : checkTreeNode 12 85 12 [3,1,11,9,5,10,7,0,0,6,2] [] [] t152116 = true := by
  decide +kernel
def t152115 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152115_ok : checkTreeNode 12 85 12 [3,1,0,9,5,10,7,0,0,6,2] [11] [] t152115 = true := by
  decide +kernel
def t152114 : CertTree := (.advance 4 6 t182410)
theorem t152114_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,11,10,9,6,2] [] [] t152114 = true := by
  dsimp only [t152114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182410_ok]
  decide +kernel
def t152113 : CertTree := (.advance 4 6 t182409)
theorem t152113_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,0,10,9,6,2] [] [] t152113 = true := by
  dsimp only [t152113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182409_ok]
  decide +kernel
def t152112 : CertTree := (.conflictDup 0 3 8 10)
theorem t152112_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,0,10,9,6,2] [] [] t152112 = true := by
  decide +kernel
def t152111 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152111_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,0,10,9,6,2] [11] [] t152111 = true := by
  decide +kernel
def t152110 : CertTree := (.conflictDup 5 7 8 11)
theorem t152110_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,11,9,10,6,2] [] [] t152110 = true := by
  decide +kernel
def t152109 : CertTree := (.conflictDup 3 5 8 10)
theorem t152109_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,0,9,10,6,2] [] [] t152109 = true := by
  decide +kernel
def t152108 : CertTree := (.conflictDup 1 3 4 6)
theorem t152108_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,0,9,10,6,2] [] [] t152108 = true := by
  decide +kernel
def t152107 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152107_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,0,9,10,6,2] [11] [] t152107 = true := by
  decide +kernel
def t152106 : CertTree := (.conflictDup 6 8 8 11)
theorem t152106_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,10,9,11,6,2] [] [] t152106 = true := by
  decide +kernel
def t152105 : CertTree := (.advance 4 6 t182408)
theorem t152105_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,10,9,0,6,2] [] [] t152105 = true := by
  dsimp only [t152105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182408_ok]
  decide +kernel
def t152104 : CertTree := (.conflictDup 1 3 4 6)
theorem t152104_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,10,9,0,6,2] [] [] t152104 = true := by
  decide +kernel
def t152103 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152103_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,10,9,0,6,2] [11] [] t152103 = true := by
  decide +kernel
def t152102 : CertTree := (.advance 4 6 t182407)
theorem t152102_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,0,9,11,6,2] [] [] t152102 = true := by
  dsimp only [t152102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182407_ok]
  decide +kernel
def t152101 : CertTree := (.advance 4 6 t182406)
theorem t152101_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,11,9,0,6,2] [] [] t152101 = true := by
  dsimp only [t152101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182406_ok]
  decide +kernel
def t152100 : CertTree := (.conflictDup 1 3 4 6)
theorem t152100_ok : checkTreeNode 12 85 12 [3,1,11,10,5,7,0,9,0,6,2] [] [] t152100 = true := by
  decide +kernel
def t152099 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152099_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,0,9,0,6,2] [11] [] t152099 = true := by
  decide +kernel
def t152098 : CertTree := (.conflictDup 6 8 8 11)
theorem t152098_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,9,10,11,6,2] [] [] t152098 = true := by
  decide +kernel
def t152097 : CertTree := (.conflictDup 3 5 5 7)
theorem t152097_ok : checkTreeNode 12 85 12 [3,1,0,11,5,7,9,10,0,6,2] [] [] t152097 = true := by
  decide +kernel
def t152096 : CertTree := (.conflictDup 1 3 4 6)
theorem t152096_ok : checkTreeNode 12 85 12 [3,1,11,0,5,7,9,10,0,6,2] [] [] t152096 = true := by
  decide +kernel
def t152095 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152095_ok : checkTreeNode 12 85 12 [3,1,0,0,5,7,9,10,0,6,2] [11] [] t152095 = true := by
  decide +kernel
def t152094 : CertTree := (.advance 4 6 t182405)
theorem t152094_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,9,0,11,6,2] [] [] t152094 = true := by
  dsimp only [t152094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182405_ok]
  decide +kernel
def t152093 : CertTree := (.advance 4 6 t182404)
theorem t152093_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,9,11,0,6,2] [] [] t152093 = true := by
  dsimp only [t152093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182404_ok]
  decide +kernel
def t152092 : CertTree := (.conflictDup 2 4 4 7)
theorem t152092_ok : checkTreeNode 12 85 12 [3,1,11,10,5,7,9,0,0,6,2] [] [] t152092 = true := by
  decide +kernel
def t152091 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152091_ok : checkTreeNode 12 85 12 [3,1,0,10,5,7,9,0,0,6,2] [11] [] t152091 = true := by
  decide +kernel
def t152090 : CertTree := (.conflictDup 3 6 7 9)
theorem t152090_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,11,10,6,2] [] [] t152090 = true := by
  decide +kernel
def t152089 : CertTree := (.conflictDup 5 7 8 11)
theorem t152089_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,11,0,10,6,2] [] [] t152089 = true := by
  decide +kernel
def t152088 : CertTree := (.conflictDup 1 3 4 6)
theorem t152088_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,0,0,10,6,2] [] [] t152088 = true := by
  decide +kernel
def t152087 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t152087_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,0,10,6,2] [11] [] t152087 = true := by
  decide +kernel
def t152086 : CertTree := (.conflictDup 3 6 7 9)
theorem t152086_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,10,11,6,2] [] [] t152086 = true := by
  decide +kernel
def t152085 : CertTree := (.conflictDup 3 6 6 8)
theorem t152085_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,11,10,0,6,2] [] [] t152085 = true := by
  decide +kernel
def t152084 : CertTree := (.conflictDup 1 3 4 6)
theorem t152084_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,0,10,0,6,2] [] [] t152084 = true := by
  decide +kernel
def t152083 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152083_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,0,10,0,6,2] [11] [] t152083 = true := by
  decide +kernel
def t152082 : CertTree := (.conflictDup 5 7 8 10)
theorem t152082_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,10,0,11,6,2] [] [] t152082 = true := by
  decide +kernel
def t152081 : CertTree := (.conflictDup 3 6 6 8)
theorem t152081_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,10,11,0,6,2] [] [] t152081 = true := by
  decide +kernel
def t152080 : CertTree := (.conflictDup 1 3 4 6)
theorem t152080_ok : checkTreeNode 12 85 12 [3,1,11,9,5,7,10,0,0,6,2] [] [] t152080 = true := by
  decide +kernel
def t152079 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152079_ok : checkTreeNode 12 85 12 [3,1,0,9,5,7,10,0,0,6,2] [11] [] t152079 = true := by
  decide +kernel
def t152078 : CertTree := (.advance 3 5 t182403)
theorem t152078_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,11,10,9,6,2] [] [] t152078 = true := by
  dsimp only [t152078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182403_ok]
  decide +kernel
def t152077 : CertTree := (.advance 3 5 t182402)
theorem t152077_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,0,10,9,6,2] [] [] t152077 = true := by
  dsimp only [t152077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182402_ok]
  decide +kernel
def t152076 : CertTree := (.conflictDup 0 3 8 10)
theorem t152076_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,0,10,9,6,2] [] [] t152076 = true := by
  decide +kernel
def t152075 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t152075_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,0,10,9,6,2] [11] [] t152075 = true := by
  decide +kernel
def t152074 : CertTree := (.advance 3 5 t182401)
theorem t152074_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,10,11,9,6,2] [] [] t152074 = true := by
  dsimp only [t152074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182401_ok]
  decide +kernel
def t152073 : CertTree := (.advance 3 5 t182400)
theorem t152073_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,10,0,9,6,2] [] [] t152073 = true := by
  dsimp only [t152073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182400_ok]
  decide +kernel
def t152072 : CertTree := (.conflictDup 0 3 8 10)
theorem t152072_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,10,0,9,6,2] [] [] t152072 = true := by
  decide +kernel
def t152071 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152071_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,10,0,9,6,2] [11] [] t152071 = true := by
  decide +kernel
def t152070 : CertTree := (.advance 3 5 t182399)
theorem t152070_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,11,9,10,6,2] [] [] t152070 = true := by
  dsimp only [t152070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182399_ok]
  decide +kernel
def t152069 : CertTree := (.conflictDup 4 6 8 10)
theorem t152069_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,0,9,10,6,2] [] [] t152069 = true := by
  decide +kernel
def t152068 : CertTree := (.conflictDup 2 4 8 11)
theorem t152068_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,0,9,10,6,2] [] [] t152068 = true := by
  decide +kernel
def t152067 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t152067_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,0,9,10,6,2] [11] [] t152067 = true := by
  decide +kernel
def t152066 : CertTree := (.conflictDup 6 8 8 11)
theorem t152066_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,10,9,11,6,2] [] [] t152066 = true := by
  decide +kernel
def t152065 : CertTree := (.advance 3 5 t182398)
theorem t152065_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,10,9,0,6,2] [] [] t152065 = true := by
  dsimp only [t152065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182398_ok]
  decide +kernel
def t152064 : CertTree := (.conflictDup 1 4 6 8)
theorem t152064_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,10,9,0,6,2] [] [] t152064 = true := by
  decide +kernel
def t152063 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152063_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,10,9,0,6,2] [11] [] t152063 = true := by
  decide +kernel
def t152062 : CertTree := (.advance 3 5 t182397)
theorem t152062_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,0,9,11,6,2] [] [] t152062 = true := by
  dsimp only [t152062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182397_ok]
  decide +kernel
def t152061 : CertTree := (.advance 3 5 t182396)
theorem t152061_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,11,9,0,6,2] [] [] t152061 = true := by
  dsimp only [t152061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182396_ok]
  decide +kernel
def t152060 : CertTree := (.conflictDup 0 3 4 6)
theorem t152060_ok : checkTreeNode 12 85 12 [3,1,11,7,5,10,0,9,0,6,2] [] [] t152060 = true := by
  decide +kernel
def t152059 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152059_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,0,9,0,6,2] [11] [] t152059 = true := by
  decide +kernel
def t152058 : CertTree := (.advance 3 5 t182395)
theorem t152058_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,11,10,6,2] [] [] t152058 = true := by
  dsimp only [t152058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182395_ok]
  decide +kernel
def t152057 : CertTree := (.conflictDup 4 6 8 10)
theorem t152057_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,9,0,10,6,2] [] [] t152057 = true := by
  decide +kernel
def t152056 : CertTree := (.conflictDup 2 4 8 11)
theorem t152056_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,9,0,10,6,2] [] [] t152056 = true := by
  decide +kernel
def t152055 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152055_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,0,10,6,2] [11] [] t152055 = true := by
  decide +kernel
def t152054 : CertTree := (.conflictDup 6 8 8 11)
theorem t152054_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,10,11,6,2] [] [] t152054 = true := by
  decide +kernel
def t152053 : CertTree := (.advance 3 5 t182394)
theorem t152053_ok : checkTreeNode 12 85 12 [3,1,0,7,5,11,9,10,0,6,2] [] [] t152053 = true := by
  dsimp only [t152053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182394_ok]
  decide +kernel
def t152052 : CertTree := (.conflictDup 1 4 6 8)
theorem t152052_ok : checkTreeNode 12 85 12 [3,1,11,7,5,0,9,10,0,6,2] [] [] t152052 = true := by
  decide +kernel
def t152051 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152051_ok : checkTreeNode 12 85 12 [3,1,0,7,5,0,9,10,0,6,2] [11] [] t152051 = true := by
  decide +kernel
def t152050 : CertTree := (.conflictDup 5 7 8 11)
theorem t152050_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,9,0,11,6,2] [] [] t152050 = true := by
  decide +kernel
def t152049 : CertTree := (.advance 3 5 t182393)
theorem t152049_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,9,11,0,6,2] [] [] t152049 = true := by
  dsimp only [t152049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182393_ok]
  decide +kernel
def t152048 : CertTree := (.conflictDup 1 4 5 7)
theorem t152048_ok : checkTreeNode 12 85 12 [3,1,11,7,5,10,9,0,0,6,2] [] [] t152048 = true := by
  decide +kernel
def t152047 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152047_ok : checkTreeNode 12 85 12 [3,1,0,7,5,10,9,0,0,6,2] [11] [] t152047 = true := by
  decide +kernel
def t152046 : CertTree := (.conflictDup 3 6 7 9)
theorem t152046_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,0,11,10,6,2] [] [] t152046 = true := by
  decide +kernel
def t152045 : CertTree := (.advance 3 5 t182392)
theorem t152045_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,11,0,10,6,2] [] [] t152045 = true := by
  dsimp only [t152045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182392_ok]
  decide +kernel
def t152044 : CertTree := (.conflictDup 2 4 8 11)
theorem t152044_ok : checkTreeNode 12 85 12 [3,1,11,7,5,9,0,0,10,6,2] [] [] t152044 = true := by
  decide +kernel
def t152043 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t152043_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,0,0,10,6,2] [11] [] t152043 = true := by
  decide +kernel
def t152042 : CertTree := (.conflictDup 3 6 7 9)
theorem t152042_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,0,10,11,6,2] [] [] t152042 = true := by
  decide +kernel
def t152041 : CertTree := (.conflictDup 3 6 6 8)
theorem t152041_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,11,10,0,6,2] [] [] t152041 = true := by
  decide +kernel
def t152040 : CertTree := (.conflictDup 1 3 3 5)
theorem t152040_ok : checkTreeNode 12 85 12 [3,1,11,7,5,9,0,10,0,6,2] [] [] t152040 = true := by
  decide +kernel
def t152039 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152039_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,0,10,0,6,2] [11] [] t152039 = true := by
  decide +kernel
def t152038 : CertTree := (.conflictDup 5 7 8 11)
theorem t152038_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,10,0,11,6,2] [] [] t152038 = true := by
  decide +kernel
def t152037 : CertTree := (.conflictDup 3 6 6 8)
theorem t152037_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,10,11,0,6,2] [] [] t152037 = true := by
  decide +kernel
def t152036 : CertTree := (.conflictDup 1 4 5 7)
theorem t152036_ok : checkTreeNode 12 85 12 [3,1,11,7,5,9,10,0,0,6,2] [] [] t152036 = true := by
  decide +kernel
def t152035 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152035_ok : checkTreeNode 12 85 12 [3,1,0,7,5,9,10,0,0,6,2] [11] [] t152035 = true := by
  decide +kernel
def t112434 : CertTree := (.conflictDup 6 8 8 11)
theorem t112434_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,10,9,6,2] [] [] t112434 = true := by
  decide +kernel
def t112433 : CertTree := (.conflictDup 5 7 8 11)
theorem t112433_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,7,0,9,6,2] [] [] t112433 = true := by
  decide +kernel
def t112432 : CertTree := (.conflictDup 3 5 8 10)
theorem t112432_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,7,0,9,6,2] [] [] t112432 = true := by
  decide +kernel
def t112431 : CertTree := (.advance 1 3 t152144)
theorem t112431_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,7,0,9,6,2] [] [] t112431 = true := by
  dsimp only [t112431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152144_ok]
  decide +kernel
def t112430 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t112430_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,0,9,6,2] [10] [] t112430 = true := by
  decide +kernel
def t112429 : CertTree := (.conflictDup 6 8 8 10)
theorem t112429_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,9,10,6,2] [] [] t112429 = true := by
  decide +kernel
def t112428 : CertTree := (.branch false t152140 [(2,t152141),(3,t152142),(8,t152143)])
theorem t112428_ok : checkTreeNode 12 85 11 [3,1,0,0,5,10,7,9,0,6,2] [] [] t112428 = true := by
  dsimp only [t112428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152140_ok,t152141_ok,t152142_ok,t152143_ok]
  decide +kernel
def t112427 : CertTree := (.branch false t152136 [(2,t152137),(5,t152138),(8,t152139)])
theorem t112427_ok : checkTreeNode 12 85 11 [3,1,0,10,5,0,7,9,0,6,2] [] [] t112427 = true := by
  dsimp only [t112427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152136_ok,t152137_ok,t152138_ok,t152139_ok]
  decide +kernel
def t112426 : CertTree := (.advance 1 3 t152135)
theorem t112426_ok : checkTreeNode 12 85 11 [3,1,10,0,5,0,7,9,0,6,2] [] [] t112426 = true := by
  dsimp only [t112426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152135_ok]
  decide +kernel
def t112425 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t112425_ok : checkTreeNode 12 85 11 [3,1,0,0,5,0,7,9,0,6,2] [10] [] t112425 = true := by
  decide +kernel
def t112424 : CertTree := (.conflictDup 5 7 8 10)
theorem t112424_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,0,10,6,2] [] [] t112424 = true := by
  decide +kernel
def t112423 : CertTree := (.branch false t152131 [(2,t152132),(3,t152133),(8,t152134)])
theorem t112423_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,10,0,6,2] [] [] t112423 = true := by
  dsimp only [t112423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152131_ok,t152132_ok,t152133_ok,t152134_ok]
  decide +kernel
def t112422 : CertTree := (.branch false t152127 [(2,t152128),(7,t152129),(8,t152130)])
theorem t112422_ok : checkTreeNode 12 85 11 [3,1,0,10,5,9,7,0,0,6,2] [] [] t112422 = true := by
  dsimp only [t112422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152127_ok,t152128_ok,t152129_ok,t152130_ok]
  decide +kernel
def t112421 : CertTree := (.conflictDup 0 3 4 6)
theorem t112421_ok : checkTreeNode 12 85 11 [3,1,10,0,5,9,7,0,0,6,2] [] [] t112421 = true := by
  decide +kernel
def t112420 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112420_ok : checkTreeNode 12 85 11 [3,1,0,0,5,9,7,0,0,6,2] [10] [] t112420 = true := by
  decide +kernel
def t112419 : CertTree := (.branch false t152123 [(2,t152124),(5,t152125),(7,t152126)])
theorem t112419_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,7,0,10,6,2] [] [] t112419 = true := by
  dsimp only [t112419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152123_ok,t152124_ok,t152125_ok,t152126_ok]
  decide +kernel
def t112418 : CertTree := (.branch false t152119 [(2,t152120),(5,t152121),(8,t152122)])
theorem t112418_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,7,10,0,6,2] [] [] t112418 = true := by
  dsimp only [t112418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152119_ok,t152120_ok,t152121_ok,t152122_ok]
  decide +kernel
def t112417 : CertTree := (.branch false t152115 [(2,t152116),(7,t152117),(8,t152118)])
theorem t112417_ok : checkTreeNode 12 85 11 [3,1,0,9,5,10,7,0,0,6,2] [] [] t112417 = true := by
  dsimp only [t112417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152115_ok,t152116_ok,t152117_ok,t152118_ok]
  decide +kernel
def t112416 : CertTree := (.conflictDup 0 3 3 5)
theorem t112416_ok : checkTreeNode 12 85 11 [3,1,10,9,5,0,7,0,0,6,2] [] [] t112416 = true := by
  decide +kernel
def t112415 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112415_ok : checkTreeNode 12 85 11 [3,1,0,9,5,0,7,0,0,6,2] [10] [] t112415 = true := by
  decide +kernel
def t112414 : CertTree := (.branch false t152111 [(2,t152112),(3,t152113),(6,t152114)])
theorem t112414_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,10,9,6,2] [] [] t112414 = true := by
  dsimp only [t112414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152111_ok,t152112_ok,t152113_ok,t152114_ok]
  decide +kernel
def t112413 : CertTree := (.conflictDup 5 7 8 11)
theorem t112413_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,10,0,9,6,2] [] [] t112413 = true := by
  decide +kernel
def t112412 : CertTree := (.conflictDup 3 5 8 10)
theorem t112412_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,0,0,9,6,2] [] [] t112412 = true := by
  decide +kernel
def t112411 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t112411_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,0,0,9,6,2] [] [] t112411 = true := by
  decide +kernel
def t112410 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t112410_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,0,9,6,2] [10] [] t112410 = true := by
  decide +kernel
def t112409 : CertTree := (.branch false t152107 [(2,t152108),(3,t152109),(6,t152110)])
theorem t112409_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,9,10,6,2] [] [] t112409 = true := by
  dsimp only [t112409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152107_ok,t152108_ok,t152109_ok,t152110_ok]
  decide +kernel
def t112408 : CertTree := (.branch false t152103 [(2,t152104),(3,t152105),(8,t152106)])
theorem t112408_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,10,9,0,6,2] [] [] t112408 = true := by
  dsimp only [t112408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152103_ok,t152104_ok,t152105_ok,t152106_ok]
  decide +kernel
def t112407 : CertTree := (.branch false t152099 [(2,t152100),(6,t152101),(8,t152102)])
theorem t112407_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,0,9,0,6,2] [] [] t112407 = true := by
  dsimp only [t112407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152099_ok,t152100_ok,t152101_ok,t152102_ok]
  decide +kernel
def t112406 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t112406_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,0,9,0,6,2] [] [] t112406 = true := by
  decide +kernel
def t112405 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112405_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,0,9,0,6,2] [10] [] t112405 = true := by
  decide +kernel
def t112404 : CertTree := (.conflictDup 5 7 8 10)
theorem t112404_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,0,10,6,2] [] [] t112404 = true := by
  decide +kernel
def t112403 : CertTree := (.branch false t152095 [(2,t152096),(3,t152097),(8,t152098)])
theorem t112403_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,10,0,6,2] [] [] t112403 = true := by
  dsimp only [t112403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152095_ok,t152096_ok,t152097_ok,t152098_ok]
  decide +kernel
def t112402 : CertTree := (.branch false t152091 [(2,t152092),(7,t152093),(8,t152094)])
theorem t112402_ok : checkTreeNode 12 85 11 [3,1,0,10,5,7,9,0,0,6,2] [] [] t112402 = true := by
  dsimp only [t112402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152091_ok,t152092_ok,t152093_ok,t152094_ok]
  decide +kernel
def t112401 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t112401_ok : checkTreeNode 12 85 11 [3,1,10,0,5,7,9,0,0,6,2] [] [] t112401 = true := by
  decide +kernel
def t112400 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112400_ok : checkTreeNode 12 85 11 [3,1,0,0,5,7,9,0,0,6,2] [10] [] t112400 = true := by
  decide +kernel
def t112399 : CertTree := (.branch false t152087 [(2,t152088),(6,t152089),(7,t152090)])
theorem t112399_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,0,10,6,2] [] [] t112399 = true := by
  dsimp only [t112399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152087_ok,t152088_ok,t152089_ok,t152090_ok]
  decide +kernel
def t112398 : CertTree := (.branch false t152083 [(2,t152084),(6,t152085),(8,t152086)])
theorem t112398_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,10,0,6,2] [] [] t112398 = true := by
  dsimp only [t112398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152083_ok,t152084_ok,t152085_ok,t152086_ok]
  decide +kernel
def t112397 : CertTree := (.branch false t152079 [(2,t152080),(7,t152081),(8,t152082)])
theorem t112397_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,10,0,0,6,2] [] [] t112397 = true := by
  dsimp only [t112397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152079_ok,t152080_ok,t152081_ok,t152082_ok]
  decide +kernel
def t112396 : CertTree := (.conflictDup 0 3 3 5)
theorem t112396_ok : checkTreeNode 12 85 11 [3,1,10,9,5,7,0,0,0,6,2] [] [] t112396 = true := by
  decide +kernel
def t112395 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112395_ok : checkTreeNode 12 85 11 [3,1,0,9,5,7,0,0,0,6,2] [10] [] t112395 = true := by
  decide +kernel
def t112394 : CertTree := (.branch false t152075 [(2,t152076),(5,t152077),(6,t152078)])
theorem t112394_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,10,9,6,2] [] [] t112394 = true := by
  dsimp only [t112394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152075_ok,t152076_ok,t152077_ok,t152078_ok]
  decide +kernel
def t112393 : CertTree := (.branch false t152071 [(2,t152072),(5,t152073),(7,t152074)])
theorem t112393_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,10,0,9,6,2] [] [] t112393 = true := by
  dsimp only [t112393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152071_ok,t152072_ok,t152073_ok,t152074_ok]
  decide +kernel
def t112392 : CertTree := (.conflictDup 4 6 8 10)
theorem t112392_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,0,0,9,6,2] [] [] t112392 = true := by
  decide +kernel
def t112391 : CertTree := (.conflictDup 2 4 8 11)
theorem t112391_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,0,0,9,6,2] [] [] t112391 = true := by
  decide +kernel
def t112390 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t112390_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,0,9,6,2] [10] [] t112390 = true := by
  decide +kernel
def t112389 : CertTree := (.branch false t152067 [(2,t152068),(5,t152069),(6,t152070)])
theorem t112389_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,9,10,6,2] [] [] t112389 = true := by
  dsimp only [t112389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152067_ok,t152068_ok,t152069_ok,t152070_ok]
  decide +kernel
def t112388 : CertTree := (.branch false t152063 [(2,t152064),(5,t152065),(8,t152066)])
theorem t112388_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,10,9,0,6,2] [] [] t112388 = true := by
  dsimp only [t112388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152063_ok,t152064_ok,t152065_ok,t152066_ok]
  decide +kernel
def t112387 : CertTree := (.branch false t152059 [(2,t152060),(6,t152061),(8,t152062)])
theorem t112387_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,0,9,0,6,2] [] [] t112387 = true := by
  dsimp only [t112387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152059_ok,t152060_ok,t152061_ok,t152062_ok]
  decide +kernel
def t112386 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t112386_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,0,9,0,6,2] [] [] t112386 = true := by
  decide +kernel
def t112385 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t112385_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,0,9,0,6,2] [10] [] t112385 = true := by
  decide +kernel
def t112384 : CertTree := (.branch false t152055 [(2,t152056),(5,t152057),(7,t152058)])
theorem t112384_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,9,0,10,6,2] [] [] t112384 = true := by
  dsimp only [t112384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152055_ok,t152056_ok,t152057_ok,t152058_ok]
  decide +kernel
def t112383 : CertTree := (.branch false t152051 [(2,t152052),(5,t152053),(8,t152054)])
theorem t112383_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,9,10,0,6,2] [] [] t112383 = true := by
  dsimp only [t112383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152051_ok,t152052_ok,t152053_ok,t152054_ok]
  decide +kernel
def t112382 : CertTree := (.branch false t152047 [(2,t152048),(7,t152049),(8,t152050)])
theorem t112382_ok : checkTreeNode 12 85 11 [3,1,0,7,5,10,9,0,0,6,2] [] [] t112382 = true := by
  dsimp only [t112382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152047_ok,t152048_ok,t152049_ok,t152050_ok]
  decide +kernel
def t112381 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t112381_ok : checkTreeNode 12 85 11 [3,1,10,7,5,0,9,0,0,6,2] [] [] t112381 = true := by
  decide +kernel
def t112380 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112380_ok : checkTreeNode 12 85 11 [3,1,0,7,5,0,9,0,0,6,2] [10] [] t112380 = true := by
  decide +kernel
def t112379 : CertTree := (.branch false t152043 [(2,t152044),(6,t152045),(7,t152046)])
theorem t112379_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,0,0,10,6,2] [] [] t112379 = true := by
  dsimp only [t112379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152043_ok,t152044_ok,t152045_ok,t152046_ok]
  decide +kernel
def t112378 : CertTree := (.branch false t152039 [(2,t152040),(6,t152041),(8,t152042)])
theorem t112378_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,0,10,0,6,2] [] [] t112378 = true := by
  dsimp only [t112378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152039_ok,t152040_ok,t152041_ok,t152042_ok]
  decide +kernel
def t112377 : CertTree := (.branch false t152035 [(2,t152036),(7,t152037),(8,t152038)])
theorem t112377_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,10,0,0,6,2] [] [] t112377 = true := by
  dsimp only [t112377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152035_ok,t152036_ok,t152037_ok,t152038_ok]
  decide +kernel
def t112376 : CertTree := (.conflictDup 0 3 4 6)
theorem t112376_ok : checkTreeNode 12 85 11 [3,1,10,7,5,9,0,0,0,6,2] [] [] t112376 = true := by
  decide +kernel
def t112375 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112375_ok : checkTreeNode 12 85 11 [3,1,0,7,5,9,0,0,0,6,2] [10] [] t112375 = true := by
  decide +kernel
def t73829 : CertTree := (.branch false t112430 [(2,t112431),(3,t112432),(5,t112433),(7,t112434)])
theorem t73829_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,0,9,6,2] [] [] t73829 = true := by
  dsimp only [t73829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112430_ok,t112431_ok,t112432_ok,t112433_ok,t112434_ok]
  decide +kernel
def t73828 : CertTree := (.branch false t112425 [(2,t112426),(3,t112427),(5,t112428),(8,t112429)])
theorem t73828_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,9,0,6,2] [] [] t73828 = true := by
  dsimp only [t73828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112425_ok,t112426_ok,t112427_ok,t112428_ok,t112429_ok]
  decide +kernel
def t73827 : CertTree := (.branch false t112420 [(2,t112421),(3,t112422),(7,t112423),(8,t112424)])
theorem t73827_ok : checkTreeNode 12 85 10 [3,1,0,0,5,9,7,0,0,6,2] [] [] t73827 = true := by
  dsimp only [t73827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112420_ok,t112421_ok,t112422_ok,t112423_ok,t112424_ok]
  decide +kernel
def t73826 : CertTree := (.branch false t112415 [(2,t112416),(5,t112417),(7,t112418),(8,t112419)])
theorem t73826_ok : checkTreeNode 12 85 10 [3,1,0,9,5,0,7,0,0,6,2] [] [] t73826 = true := by
  dsimp only [t73826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112415_ok,t112416_ok,t112417_ok,t112418_ok,t112419_ok]
  decide +kernel
def t73825 : CertTree := (.dual 1 [(1,p 0x99084063182108)] [])
theorem t73825_ok : checkTreeNode 12 85 10 [3,1,9,0,5,0,7,0,0,6,2] [] [] t73825 = true := by
  decide +kernel
def t73824 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t73824_ok : checkTreeNode 12 85 10 [3,1,0,0,5,0,7,0,0,6,2] [9] [] t73824 = true := by
  decide +kernel
def t73823 : CertTree := (.branch false t112410 [(2,t112411),(3,t112412),(6,t112413),(7,t112414)])
theorem t73823_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,0,9,6,2] [] [] t73823 = true := by
  dsimp only [t73823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112410_ok,t112411_ok,t112412_ok,t112413_ok,t112414_ok]
  decide +kernel
def t73822 : CertTree := (.branch false t112405 [(2,t112406),(3,t112407),(6,t112408),(8,t112409)])
theorem t73822_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,9,0,6,2] [] [] t73822 = true := by
  dsimp only [t73822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112405_ok,t112406_ok,t112407_ok,t112408_ok,t112409_ok]
  decide +kernel
def t73821 : CertTree := (.branch false t112400 [(2,t112401),(3,t112402),(7,t112403),(8,t112404)])
theorem t73821_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,9,0,0,6,2] [] [] t73821 = true := by
  dsimp only [t73821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112400_ok,t112401_ok,t112402_ok,t112403_ok,t112404_ok]
  decide +kernel
def t73820 : CertTree := (.branch false t112395 [(2,t112396),(6,t112397),(7,t112398),(8,t112399)])
theorem t73820_ok : checkTreeNode 12 85 10 [3,1,0,9,5,7,0,0,0,6,2] [] [] t73820 = true := by
  dsimp only [t73820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112395_ok,t112396_ok,t112397_ok,t112398_ok,t112399_ok]
  decide +kernel
def t73819 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t73819_ok : checkTreeNode 12 85 10 [3,1,9,0,5,7,0,0,0,6,2] [] [] t73819 = true := by
  decide +kernel
def t73818 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73818_ok : checkTreeNode 12 85 10 [3,1,0,0,5,7,0,0,0,6,2] [9] [] t73818 = true := by
  decide +kernel
def t73817 : CertTree := (.branch false t112390 [(2,t112391),(5,t112392),(6,t112393),(7,t112394)])
theorem t73817_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,0,9,6,2] [] [] t73817 = true := by
  dsimp only [t73817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112390_ok,t112391_ok,t112392_ok,t112393_ok,t112394_ok]
  decide +kernel
def t73816 : CertTree := (.branch false t112385 [(2,t112386),(5,t112387),(6,t112388),(8,t112389)])
theorem t73816_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,9,0,6,2] [] [] t73816 = true := by
  dsimp only [t73816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112385_ok,t112386_ok,t112387_ok,t112388_ok,t112389_ok]
  decide +kernel
def t73815 : CertTree := (.branch false t112380 [(2,t112381),(5,t112382),(7,t112383),(8,t112384)])
theorem t73815_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,9,0,0,6,2] [] [] t73815 = true := by
  dsimp only [t73815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112380_ok,t112381_ok,t112382_ok,t112383_ok,t112384_ok]
  decide +kernel
def t73814 : CertTree := (.branch false t112375 [(2,t112376),(6,t112377),(7,t112378),(8,t112379)])
theorem t73814_ok : checkTreeNode 12 85 10 [3,1,0,7,5,9,0,0,0,6,2] [] [] t73814 = true := by
  dsimp only [t73814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112375_ok,t112376_ok,t112377_ok,t112378_ok,t112379_ok]
  decide +kernel
def t73813 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t73813_ok : checkTreeNode 12 85 10 [3,1,9,7,5,0,0,0,0,6,2] [] [] t73813 = true := by
  decide +kernel
def t73812 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t73812_ok : checkTreeNode 12 85 10 [3,1,0,7,5,0,0,0,0,6,2] [9] [] t73812 = true := by
  decide +kernel
def t39798 : CertTree := (.branch false t73824 [(2,t73825),(3,t73826),(5,t73827),(7,t73828),(8,t73829)])
theorem t39798_ok : checkTreeNode 12 85 9 [3,1,0,0,5,0,7,0,0,6,2] [] [] t39798 = true := by
  dsimp only [t39798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73824_ok,t73825_ok,t73826_ok,t73827_ok,t73828_ok,t73829_ok]
  decide +kernel
def t39797 : CertTree := (.branch false t73818 [(2,t73819),(3,t73820),(6,t73821),(7,t73822),(8,t73823)])
theorem t39797_ok : checkTreeNode 12 85 9 [3,1,0,0,5,7,0,0,0,6,2] [] [] t39797 = true := by
  dsimp only [t39797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73818_ok,t73819_ok,t73820_ok,t73821_ok,t73822_ok,t73823_ok]
  decide +kernel
def t39796 : CertTree := (.branch false t73812 [(2,t73813),(5,t73814),(6,t73815),(7,t73816),(8,t73817)])
theorem t39796_ok : checkTreeNode 12 85 9 [3,1,0,7,5,0,0,0,0,6,2] [] [] t39796 = true := by
  dsimp only [t39796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73812_ok,t73813_ok,t73814_ok,t73815_ok,t73816_ok,t73817_ok]
  decide +kernel
def t19690 : CertTree := (.advance 9 11 t39798)
theorem t19690_ok : checkTreeNode 12 85 8 [3,1,0,0,5,0,7,0,0,6,2] [] [] t19690 = true := by
  dsimp only [t19690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39798_ok]
  decide +kernel
def t19689 : CertTree := (.advance 9 11 t39797)
theorem t19689_ok : checkTreeNode 12 85 8 [3,1,0,0,5,7,0,0,0,6,2] [] [] t19689 = true := by
  dsimp only [t19689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39797_ok]
  decide +kernel
def t19688 : CertTree := (.advance 9 11 t39796)
theorem t19688_ok : checkTreeNode 12 85 8 [3,1,0,7,5,0,0,0,0,6,2] [] [] t19688 = true := by
  dsimp only [t19688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39796_ok]
  decide +kernel
end Pure12L85
