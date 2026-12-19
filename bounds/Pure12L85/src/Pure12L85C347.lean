import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210665 : CertTree := (.conflictDup 3 6 7 10)
theorem t210665_ok : checkTreeNode 12 85 17 [1,5,12,8,14,7,3,16,4,9,2] [] [] t210665 = true := by
  decide +kernel
def t210664 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t210664_ok : checkTreeNode 12 85 17 [1,5,12,8,14,7,3,0,4,9,2] [16] [] t210664 = true := by
  decide +kernel
def t209556 : CertTree := (.branch false t210664 [(7,t210665)])
theorem t209556_ok : checkTreeNode 12 85 16 [1,5,12,8,14,7,3,0,4,9,2] [] [] t209556 = true := by
  dsimp only [t209556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210664_ok,t210665_ok]
  decide +kernel
def t205786 : CertTree := (.conflictDup 3 5 7 9)
theorem t205786_ok : checkTreeNode 12 85 15 [1,5,0,10,8,12,3,14,4,7,2] [] [] t205786 = true := by
  decide +kernel
def t205785 : CertTree := (.conflictDup 0 3 4 6)
theorem t205785_ok : checkTreeNode 12 85 15 [1,5,14,10,8,12,3,0,4,7,2] [] [] t205785 = true := by
  decide +kernel
def t205784 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205784_ok : checkTreeNode 12 85 15 [1,5,0,10,8,12,3,0,4,7,2] [14] [] t205784 = true := by
  decide +kernel
def t205783 : CertTree := (.conflictDup 1 4 7 11)
theorem t205783_ok : checkTreeNode 12 85 15 [1,5,10,12,8,0,3,14,4,7,2] [] [] t205783 = true := by
  decide +kernel
def t205782 : CertTree := (.conflictDup 2 4 4 6)
theorem t205782_ok : checkTreeNode 12 85 15 [1,5,10,12,8,14,3,0,4,7,2] [] [] t205782 = true := by
  decide +kernel
def t205781 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t205781_ok : checkTreeNode 12 85 15 [1,5,10,12,8,0,3,0,4,7,2] [14] [] t205781 = true := by
  decide +kernel
def t205780 : CertTree := (.conflictDup 4 7 7 10)
theorem t205780_ok : checkTreeNode 12 85 15 [1,5,0,8,10,12,3,14,4,7,2] [] [] t205780 = true := by
  decide +kernel
def t205779 : CertTree := (.conflictDup 2 4 4 6)
theorem t205779_ok : checkTreeNode 12 85 15 [1,5,14,8,10,12,3,0,4,7,2] [] [] t205779 = true := by
  decide +kernel
def t205778 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205778_ok : checkTreeNode 12 85 15 [1,5,0,8,10,12,3,0,4,7,2] [14] [] t205778 = true := by
  decide +kernel
def t205777 : CertTree := (.conflictDup 3 6 7 10)
theorem t205777_ok : checkTreeNode 12 85 15 [1,5,0,8,12,7,3,14,4,9,2] [] [] t205777 = true := by
  decide +kernel
def t205776 : CertTree := (.conflictDup 2 4 4 7)
theorem t205776_ok : checkTreeNode 12 85 15 [1,5,14,8,12,7,3,0,4,9,2] [] [] t205776 = true := by
  decide +kernel
def t205775 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t205775_ok : checkTreeNode 12 85 15 [1,5,0,8,12,7,3,0,4,9,2] [14] [] t205775 = true := by
  decide +kernel
def t205774 : CertTree := (.conflictDup 0 3 7 9)
theorem t205774_ok : checkTreeNode 12 85 15 [1,5,12,8,0,7,3,14,4,9,2] [] [] t205774 = true := by
  decide +kernel
def t205773 : CertTree := (.advance 8 11 t209556)
theorem t205773_ok : checkTreeNode 12 85 15 [1,5,12,8,14,7,3,0,4,9,2] [] [] t205773 = true := by
  dsimp only [t205773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209556_ok]
  decide +kernel
def t205772 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t205772_ok : checkTreeNode 12 85 15 [1,5,12,8,0,7,3,0,4,9,2] [14] [] t205772 = true := by
  decide +kernel
def t195880 : CertTree := (.branch false t205784 [(2,t205785),(7,t205786)])
theorem t195880_ok : checkTreeNode 12 85 14 [1,5,0,10,8,12,3,0,4,7,2] [] [] t195880 = true := by
  dsimp only [t195880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205784_ok,t205785_ok,t205786_ok]
  decide +kernel
def t195879 : CertTree := (.branch false t205781 [(5,t205782),(7,t205783)])
theorem t195879_ok : checkTreeNode 12 85 14 [1,5,10,12,8,0,3,0,4,7,2] [] [] t195879 = true := by
  dsimp only [t195879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205781_ok,t205782_ok,t205783_ok]
  decide +kernel
def t195878 : CertTree := (.branch false t205778 [(2,t205779),(7,t205780)])
theorem t195878_ok : checkTreeNode 12 85 14 [1,5,0,8,10,12,3,0,4,7,2] [] [] t195878 = true := by
  dsimp only [t195878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205778_ok,t205779_ok,t205780_ok]
  decide +kernel
def t195877 : CertTree := (.branch false t205775 [(2,t205776),(7,t205777)])
theorem t195877_ok : checkTreeNode 12 85 14 [1,5,0,8,12,7,3,0,4,9,2] [] [] t195877 = true := by
  dsimp only [t195877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205775_ok,t205776_ok,t205777_ok]
  decide +kernel
def t195876 : CertTree := (.branch false t205772 [(4,t205773),(7,t205774)])
theorem t195876_ok : checkTreeNode 12 85 14 [1,5,12,8,0,7,3,0,4,9,2] [] [] t195876 = true := by
  dsimp only [t195876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205772_ok,t205773_ok,t205774_ok]
  decide +kernel
def t175428 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t175428_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,3,12,4,7,2] [] [] t175428 = true := by
  decide +kernel
def t175427 : CertTree := (.advance 8 11 t195880)
theorem t175427_ok : checkTreeNode 12 85 13 [1,5,0,10,8,12,3,0,4,7,2] [] [] t175427 = true := by
  dsimp only [t175427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195880_ok]
  decide +kernel
def t175426 : CertTree := (.conflictDup 0 3 3 5)
theorem t175426_ok : checkTreeNode 12 85 13 [1,5,12,10,8,0,3,0,4,7,2] [] [] t175426 = true := by
  decide +kernel
def t175425 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175425_ok : checkTreeNode 12 85 13 [1,5,0,10,8,0,3,0,4,7,2] [12] [] t175425 = true := by
  decide +kernel
def t175424 : CertTree := (.conflictDup 0 3 7 9)
theorem t175424_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,3,12,4,7,2] [] [] t175424 = true := by
  decide +kernel
def t175423 : CertTree := (.conflictDup 1 3 5 7)
theorem t175423_ok : checkTreeNode 12 85 13 [1,5,10,0,8,12,3,0,4,7,2] [] [] t175423 = true := by
  decide +kernel
def t175422 : CertTree := (.advance 8 11 t195879)
theorem t175422_ok : checkTreeNode 12 85 13 [1,5,10,12,8,0,3,0,4,7,2] [] [] t175422 = true := by
  dsimp only [t175422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195879_ok]
  decide +kernel
def t175421 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t175421_ok : checkTreeNode 12 85 13 [1,5,10,0,8,0,3,0,4,7,2] [12] [] t175421 = true := by
  decide +kernel
def t175420 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t175420_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,3,12,4,7,2] [] [] t175420 = true := by
  decide +kernel
def t175419 : CertTree := (.advance 8 11 t195878)
theorem t175419_ok : checkTreeNode 12 85 13 [1,5,0,8,10,12,3,0,4,7,2] [] [] t175419 = true := by
  dsimp only [t175419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195878_ok]
  decide +kernel
def t175418 : CertTree := (.conflictDup 0 3 3 5)
theorem t175418_ok : checkTreeNode 12 85 13 [1,5,12,8,10,0,3,0,4,7,2] [] [] t175418 = true := by
  decide +kernel
def t175417 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t175417_ok : checkTreeNode 12 85 13 [1,5,0,8,10,0,3,0,4,7,2] [12] [] t175417 = true := by
  decide +kernel
def t175416 : CertTree := (.conflictDup 6 8 8 11)
theorem t175416_ok : checkTreeNode 12 85 13 [1,5,0,8,0,7,3,12,4,9,2] [] [] t175416 = true := by
  decide +kernel
def t175415 : CertTree := (.advance 8 10 t195877)
theorem t175415_ok : checkTreeNode 12 85 13 [1,5,0,8,12,7,3,0,4,9,2] [] [] t175415 = true := by
  dsimp only [t175415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195877_ok]
  decide +kernel
def t175414 : CertTree := (.advance 8 10 t195876)
theorem t175414_ok : checkTreeNode 12 85 13 [1,5,12,8,0,7,3,0,4,9,2] [] [] t175414 = true := by
  dsimp only [t175414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195876_ok]
  decide +kernel
def t175413 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t175413_ok : checkTreeNode 12 85 13 [1,5,0,8,0,7,3,0,4,9,2] [12] [] t175413 = true := by
  decide +kernel
def t141695 : CertTree := (.conflictDup 0 3 9 11)
theorem t141695_ok : checkTreeNode 12 85 12 [1,7,5,0,10,6,3,0,4,11,2] [] [] t141695 = true := by
  decide +kernel
def t141694 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t141694_ok : checkTreeNode 12 85 12 [1,7,5,0,10,6,3,11,4,0,2] [] [] t141694 = true := by
  decide +kernel
def t141693 : CertTree := (.conflictDup 2 4 4 6)
theorem t141693_ok : checkTreeNode 12 85 12 [1,7,5,11,10,6,3,0,4,0,2] [] [] t141693 = true := by
  decide +kernel
def t141692 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t141692_ok : checkTreeNode 12 85 12 [1,7,5,0,10,6,3,0,4,0,2] [11] [] t141692 = true := by
  decide +kernel
def t141691 : CertTree := (.branch false t175425 [(2,t175426),(5,t175427),(7,t175428)])
theorem t141691_ok : checkTreeNode 12 85 12 [1,5,0,10,8,0,3,0,4,7,2] [] [] t141691 = true := by
  dsimp only [t141691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175425_ok,t175426_ok,t175427_ok,t175428_ok]
  decide +kernel
def t141690 : CertTree := (.branch false t175421 [(3,t175422),(5,t175423),(7,t175424)])
theorem t141690_ok : checkTreeNode 12 85 12 [1,5,10,0,8,0,3,0,4,7,2] [] [] t141690 = true := by
  dsimp only [t141690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175421_ok,t175422_ok,t175423_ok,t175424_ok]
  decide +kernel
def t141689 : CertTree := (.branch false t175417 [(2,t175418),(5,t175419),(7,t175420)])
theorem t141689_ok : checkTreeNode 12 85 12 [1,5,0,8,10,0,3,0,4,7,2] [] [] t141689 = true := by
  dsimp only [t141689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175417_ok,t175418_ok,t175419_ok,t175420_ok]
  decide +kernel
def t141688 : CertTree := (.conflictDup 3 5 8 11)
theorem t141688_ok : checkTreeNode 12 85 12 [1,5,0,9,8,7,3,0,4,11,2] [] [] t141688 = true := by
  decide +kernel
def t141687 : CertTree := (.conflictDup 4 6 7 9)
theorem t141687_ok : checkTreeNode 12 85 12 [1,5,0,9,8,7,3,11,4,0,2] [] [] t141687 = true := by
  decide +kernel
def t141686 : CertTree := (.conflictDup 0 3 3 5)
theorem t141686_ok : checkTreeNode 12 85 12 [1,5,11,9,8,7,3,0,4,0,2] [] [] t141686 = true := by
  decide +kernel
def t141685 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141685_ok : checkTreeNode 12 85 12 [1,5,0,9,8,7,3,0,4,0,2] [11] [] t141685 = true := by
  decide +kernel
def t141684 : CertTree := (.branch false t175413 [(2,t175414),(4,t175415),(7,t175416)])
theorem t141684_ok : checkTreeNode 12 85 12 [1,5,0,8,0,7,3,0,4,9,2] [] [] t141684 = true := by
  dsimp only [t141684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175413_ok,t175414_ok,t175415_ok,t175416_ok]
  decide +kernel
def t141683 : CertTree := (.conflictDup 3 5 8 11)
theorem t141683_ok : checkTreeNode 12 85 12 [1,5,0,8,9,7,3,0,4,11,2] [] [] t141683 = true := by
  decide +kernel
def t141682 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t141682_ok : checkTreeNode 12 85 12 [1,5,0,8,9,7,3,11,4,0,2] [] [] t141682 = true := by
  decide +kernel
def t141681 : CertTree := (.conflictDup 2 4 4 7)
theorem t141681_ok : checkTreeNode 12 85 12 [1,5,11,8,9,7,3,0,4,0,2] [] [] t141681 = true := by
  decide +kernel
def t141680 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t141680_ok : checkTreeNode 12 85 12 [1,5,0,8,9,7,3,0,4,0,2] [11] [] t141680 = true := by
  decide +kernel
def t141679 : CertTree := (.conflictDup 1 3 9 11)
theorem t141679_ok : checkTreeNode 12 85 12 [1,5,8,0,9,7,3,0,4,11,2] [] [] t141679 = true := by
  decide +kernel
def t141678 : CertTree := (.conflictDup 0 3 6 8)
theorem t141678_ok : checkTreeNode 12 85 12 [1,5,8,0,9,7,3,11,4,0,2] [] [] t141678 = true := by
  decide +kernel
def t141677 : CertTree := (.conflictDup 2 4 4 7)
theorem t141677_ok : checkTreeNode 12 85 12 [1,5,8,11,9,7,3,0,4,0,2] [] [] t141677 = true := by
  decide +kernel
def t141676 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t141676_ok : checkTreeNode 12 85 12 [1,5,8,0,9,7,3,0,4,0,2] [11] [] t141676 = true := by
  decide +kernel
def t141675 : CertTree := (.conflictDup 6 8 8 11)
theorem t141675_ok : checkTreeNode 12 85 12 [1,5,0,9,7,0,3,11,4,8,2] [] [] t141675 = true := by
  decide +kernel
def t141674 : CertTree := (.conflictDup 5 7 8 11)
theorem t141674_ok : checkTreeNode 12 85 12 [1,5,0,9,7,11,3,0,4,8,2] [] [] t141674 = true := by
  decide +kernel
def t141673 : CertTree := (.conflictDup 1 3 3 5)
theorem t141673_ok : checkTreeNode 12 85 12 [1,5,11,9,7,0,3,0,4,8,2] [] [] t141673 = true := by
  decide +kernel
def t141672 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141672_ok : checkTreeNode 12 85 12 [1,5,0,9,7,0,3,0,4,8,2] [11] [] t141672 = true := by
  decide +kernel
def t141671 : CertTree := (.conflictDup 6 8 8 11)
theorem t141671_ok : checkTreeNode 12 85 12 [1,5,0,7,9,0,3,11,4,8,2] [] [] t141671 = true := by
  decide +kernel
def t141670 : CertTree := (.conflictDup 5 7 8 11)
theorem t141670_ok : checkTreeNode 12 85 12 [1,5,0,7,9,11,3,0,4,8,2] [] [] t141670 = true := by
  decide +kernel
def t141669 : CertTree := (.conflictDup 1 3 3 5)
theorem t141669_ok : checkTreeNode 12 85 12 [1,5,11,7,9,0,3,0,4,8,2] [] [] t141669 = true := by
  decide +kernel
def t141668 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t141668_ok : checkTreeNode 12 85 12 [1,5,0,7,9,0,3,0,4,8,2] [11] [] t141668 = true := by
  decide +kernel
def t102786 : CertTree := (.conflictDup 1 3 9 11)
theorem t102786_ok : checkTreeNode 12 85 11 [1,7,5,0,0,6,3,0,4,10,2] [] [] t102786 = true := by
  decide +kernel
def t102785 : CertTree := (.conflictDup 0 3 6 8)
theorem t102785_ok : checkTreeNode 12 85 11 [1,7,5,0,0,6,3,10,4,0,2] [] [] t102785 = true := by
  decide +kernel
def t102784 : CertTree := (.branch false t141692 [(3,t141693),(7,t141694),(9,t141695)])
theorem t102784_ok : checkTreeNode 12 85 11 [1,7,5,0,10,6,3,0,4,0,2] [] [] t102784 = true := by
  dsimp only [t102784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141692_ok,t141693_ok,t141694_ok,t141695_ok]
  decide +kernel
def t102783 : CertTree := (.dual 4 [(1,p 0x172d4926420e21061e2948)] [])
theorem t102783_ok : checkTreeNode 12 85 11 [1,7,5,10,0,6,3,0,4,0,2] [] [] t102783 = true := by
  decide +kernel
def t102782 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t102782_ok : checkTreeNode 12 85 11 [1,7,5,0,0,6,3,0,4,0,2] [10] [] t102782 = true := by
  decide +kernel
def t102781 : CertTree := (.conflictDup 6 8 8 11)
theorem t102781_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,3,10,4,7,2] [] [] t102781 = true := by
  decide +kernel
def t102780 : CertTree := (.conflictDup 5 7 8 11)
theorem t102780_ok : checkTreeNode 12 85 11 [1,5,0,0,8,10,3,0,4,7,2] [] [] t102780 = true := by
  decide +kernel
def t102779 : CertTree := (.advance 8 10 t141691)
theorem t102779_ok : checkTreeNode 12 85 11 [1,5,0,10,8,0,3,0,4,7,2] [] [] t102779 = true := by
  dsimp only [t102779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141691_ok]
  decide +kernel
def t102778 : CertTree := (.advance 8 10 t141690)
theorem t102778_ok : checkTreeNode 12 85 11 [1,5,10,0,8,0,3,0,4,7,2] [] [] t102778 = true := by
  dsimp only [t102778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141690_ok]
  decide +kernel
def t102777 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t102777_ok : checkTreeNode 12 85 11 [1,5,0,0,8,0,3,0,4,7,2] [10] [] t102777 = true := by
  decide +kernel
def t102776 : CertTree := (.conflictDup 6 8 8 11)
theorem t102776_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,3,10,4,7,2] [] [] t102776 = true := by
  decide +kernel
def t102775 : CertTree := (.conflictDup 5 7 8 11)
theorem t102775_ok : checkTreeNode 12 85 11 [1,5,0,8,0,10,3,0,4,7,2] [] [] t102775 = true := by
  decide +kernel
def t102774 : CertTree := (.advance 8 10 t141689)
theorem t102774_ok : checkTreeNode 12 85 11 [1,5,0,8,10,0,3,0,4,7,2] [] [] t102774 = true := by
  dsimp only [t102774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141689_ok]
  decide +kernel
def t102773 : CertTree := (.dual 4 [(1,p 0x4c841c7962948),(1,p 0x84207962948)] [])
theorem t102773_ok : checkTreeNode 12 85 11 [1,5,10,8,0,0,3,0,4,7,2] [] [] t102773 = true := by
  decide +kernel
def t102772 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t102772_ok : checkTreeNode 12 85 11 [1,5,0,8,0,0,3,0,4,7,2] [10] [] t102772 = true := by
  decide +kernel
def t102771 : CertTree := (.branch false t141685 [(2,t141686),(7,t141687),(9,t141688)])
theorem t102771_ok : checkTreeNode 12 85 11 [1,5,0,9,8,7,3,0,4,0,2] [] [] t102771 = true := by
  dsimp only [t102771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141685_ok,t141686_ok,t141687_ok,t141688_ok]
  decide +kernel
def t102770 : CertTree := (.advance 9 11 t141684)
theorem t102770_ok : checkTreeNode 12 85 11 [1,5,0,8,0,7,3,0,4,9,2] [] [] t102770 = true := by
  dsimp only [t102770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141684_ok]
  decide +kernel
def t102769 : CertTree := (.branch false t141680 [(2,t141681),(7,t141682),(9,t141683)])
theorem t102769_ok : checkTreeNode 12 85 11 [1,5,0,8,9,7,3,0,4,0,2] [] [] t102769 = true := by
  dsimp only [t102769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141680_ok,t141681_ok,t141682_ok,t141683_ok]
  decide +kernel
def t102768 : CertTree := (.branch false t141676 [(3,t141677),(7,t141678),(9,t141679)])
theorem t102768_ok : checkTreeNode 12 85 11 [1,5,8,0,9,7,3,0,4,0,2] [] [] t102768 = true := by
  dsimp only [t102768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141676_ok,t141677_ok,t141678_ok,t141679_ok]
  decide +kernel
def t102767 : CertTree := (.branch false t141672 [(2,t141673),(5,t141674),(7,t141675)])
theorem t102767_ok : checkTreeNode 12 85 11 [1,5,0,9,7,0,3,0,4,8,2] [] [] t102767 = true := by
  dsimp only [t102767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141672_ok,t141673_ok,t141674_ok,t141675_ok]
  decide +kernel
def t102766 : CertTree := (.conflictDup 3 5 8 11)
theorem t102766_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,3,0,4,10,2] [] [] t102766 = true := by
  decide +kernel
def t102765 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t102765_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,3,10,4,0,2] [] [] t102765 = true := by
  decide +kernel
def t102764 : CertTree := (.conflictDup 1 3 4 6)
theorem t102764_ok : checkTreeNode 12 85 11 [1,5,10,9,7,8,3,0,4,0,2] [] [] t102764 = true := by
  decide +kernel
def t102763 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102763_ok : checkTreeNode 12 85 11 [1,5,0,9,7,8,3,0,4,0,2] [10] [] t102763 = true := by
  decide +kernel
def t102762 : CertTree := (.conflictDup 5 7 9 11)
theorem t102762_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,3,0,4,10,2] [] [] t102762 = true := by
  decide +kernel
def t102761 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t102761_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,3,10,4,0,2] [] [] t102761 = true := by
  decide +kernel
def t102760 : CertTree := (.conflictDup 0 3 4 6)
theorem t102760_ok : checkTreeNode 12 85 11 [1,5,10,8,7,9,3,0,4,0,2] [] [] t102760 = true := by
  decide +kernel
def t102759 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102759_ok : checkTreeNode 12 85 11 [1,5,0,8,7,9,3,0,4,0,2] [10] [] t102759 = true := by
  decide +kernel
def t102758 : CertTree := (.conflictDup 5 7 9 11)
theorem t102758_ok : checkTreeNode 12 85 11 [1,5,8,0,7,9,3,0,4,10,2] [] [] t102758 = true := by
  decide +kernel
def t102757 : CertTree := (.conflictDup 0 3 7 9)
theorem t102757_ok : checkTreeNode 12 85 11 [1,5,8,0,7,9,3,10,4,0,2] [] [] t102757 = true := by
  decide +kernel
def t102756 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t102756_ok : checkTreeNode 12 85 11 [1,5,8,10,7,9,3,0,4,0,2] [] [] t102756 = true := by
  decide +kernel
def t102755 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t102755_ok : checkTreeNode 12 85 11 [1,5,8,0,7,9,3,0,4,0,2] [10] [] t102755 = true := by
  decide +kernel
def t102754 : CertTree := (.branch false t141668 [(2,t141669),(5,t141670),(7,t141671)])
theorem t102754_ok : checkTreeNode 12 85 11 [1,5,0,7,9,0,3,0,4,8,2] [] [] t102754 = true := by
  dsimp only [t102754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t141668_ok,t141669_ok,t141670_ok,t141671_ok]
  decide +kernel
def t102753 : CertTree := (.conflictDup 3 5 8 11)
theorem t102753_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,3,0,4,10,2] [] [] t102753 = true := by
  decide +kernel
def t102752 : CertTree := (.conflictDup 4 6 6 9)
theorem t102752_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,3,10,4,0,2] [] [] t102752 = true := by
  decide +kernel
def t102751 : CertTree := (.conflictDup 2 4 4 6)
theorem t102751_ok : checkTreeNode 12 85 11 [1,5,10,7,9,8,3,0,4,0,2] [] [] t102751 = true := by
  decide +kernel
def t102750 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102750_ok : checkTreeNode 12 85 11 [1,5,0,7,9,8,3,0,4,0,2] [10] [] t102750 = true := by
  decide +kernel
def t102749 : CertTree := (.conflictDup 5 7 9 11)
theorem t102749_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,3,0,4,10,2] [] [] t102749 = true := by
  decide +kernel
def t102748 : CertTree := (.conflictDup 4 6 6 9)
theorem t102748_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,3,10,4,0,2] [] [] t102748 = true := by
  decide +kernel
def t102747 : CertTree := (.conflictDup 2 4 4 6)
theorem t102747_ok : checkTreeNode 12 85 11 [1,5,10,7,8,9,3,0,4,0,2] [] [] t102747 = true := by
  decide +kernel
def t102746 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t102746_ok : checkTreeNode 12 85 11 [1,5,0,7,8,9,3,0,4,0,2] [10] [] t102746 = true := by
  decide +kernel
def t102745 : CertTree := (.conflictDup 1 3 9 11)
theorem t102745_ok : checkTreeNode 12 85 11 [1,5,7,0,9,8,3,0,4,10,2] [] [] t102745 = true := by
  decide +kernel
def t102744 : CertTree := (.conflictDup 4 6 6 9)
theorem t102744_ok : checkTreeNode 12 85 11 [1,5,7,0,9,8,3,10,4,0,2] [] [] t102744 = true := by
  decide +kernel
def t102743 : CertTree := (.conflictDup 2 4 4 6)
theorem t102743_ok : checkTreeNode 12 85 11 [1,5,7,10,9,8,3,0,4,0,2] [] [] t102743 = true := by
  decide +kernel
def t102742 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t102742_ok : checkTreeNode 12 85 11 [1,5,7,0,9,8,3,0,4,0,2] [10] [] t102742 = true := by
  decide +kernel
def t64838 : CertTree := (.conflictDup 6 8 8 11)
theorem t64838_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,9,4,6,2] [] [] t64838 = true := by
  decide +kernel
def t64837 : CertTree := (.conflictDup 5 7 8 11)
theorem t64837_ok : checkTreeNode 12 85 10 [1,0,5,0,7,9,3,0,4,6,2] [] [] t64837 = true := by
  decide +kernel
def t64836 : CertTree := (.dual 10002 [(909,p 0x2e5a0e44731439881cc3162882),(455,p 0x992838f1cc5122082)] [])
theorem t64836_ok : checkTreeNode 12 85 10 [1,0,5,9,7,0,3,0,4,6,2] [] [] t64836 = true := by
  decide +kernel
def t64835 : CertTree := (.conflictDup 0 2 8 10)
theorem t64835_ok : checkTreeNode 12 85 10 [1,9,5,0,7,0,3,0,4,6,2] [] [] t64835 = true := by
  decide +kernel
def t64834 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t64834_ok : checkTreeNode 12 85 10 [1,0,5,0,7,0,3,0,4,6,2] [9] [] t64834 = true := by
  decide +kernel
def t64833 : CertTree := (.branch false t102782 [(3,t102783),(4,t102784),(7,t102785),(9,t102786)])
theorem t64833_ok : checkTreeNode 12 85 10 [1,7,5,0,0,6,3,0,4,0,2] [] [] t64833 = true := by
  dsimp only [t64833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102782_ok,t102783_ok,t102784_ok,t102785_ok,t102786_ok]
  decide +kernel
def t64832 : CertTree := (.conflictDup 0 3 8 10)
theorem t64832_ok : checkTreeNode 12 85 10 [1,7,5,0,6,0,3,0,4,9,2] [] [] t64832 = true := by
  decide +kernel
def t64831 : CertTree := (.conflictDup 0 3 7 9)
theorem t64831_ok : checkTreeNode 12 85 10 [1,7,5,0,6,0,3,9,4,0,2] [] [] t64831 = true := by
  decide +kernel
def t64830 : CertTree := (.conflictDup 1 3 5 7)
theorem t64830_ok : checkTreeNode 12 85 10 [1,7,5,0,6,9,3,0,4,0,2] [] [] t64830 = true := by
  decide +kernel
def t64829 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64829_ok : checkTreeNode 12 85 10 [1,7,5,9,6,0,3,0,4,0,2] [] [] t64829 = true := by
  decide +kernel
def t64828 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64828_ok : checkTreeNode 12 85 10 [1,7,5,0,6,0,3,0,4,0,2] [9] [] t64828 = true := by
  decide +kernel
def t64827 : CertTree := (.conflictDup 1 3 9 11)
theorem t64827_ok : checkTreeNode 12 85 10 [1,6,5,0,8,0,3,0,4,9,2] [] [] t64827 = true := by
  decide +kernel
def t64826 : CertTree := (.conflictDup 0 3 6 8)
theorem t64826_ok : checkTreeNode 12 85 10 [1,6,5,0,8,0,3,9,4,0,2] [] [] t64826 = true := by
  decide +kernel
def t64825 : CertTree := (.conflictDup 0 3 5 7)
theorem t64825_ok : checkTreeNode 12 85 10 [1,6,5,0,8,9,3,0,4,0,2] [] [] t64825 = true := by
  decide +kernel
def t64824 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64824_ok : checkTreeNode 12 85 10 [1,6,5,9,8,0,3,0,4,0,2] [] [] t64824 = true := by
  decide +kernel
def t64823 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64823_ok : checkTreeNode 12 85 10 [1,6,5,0,8,0,3,0,4,0,2] [9] [] t64823 = true := by
  decide +kernel
def t64822 : CertTree := (.branch false t102777 [(2,t102778),(3,t102779),(5,t102780),(7,t102781)])
theorem t64822_ok : checkTreeNode 12 85 10 [1,5,0,0,8,0,3,0,4,7,2] [] [] t64822 = true := by
  dsimp only [t64822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102777_ok,t102778_ok,t102779_ok,t102780_ok,t102781_ok]
  decide +kernel
def t64821 : CertTree := (.branch false t102772 [(2,t102773),(4,t102774),(5,t102775),(7,t102776)])
theorem t64821_ok : checkTreeNode 12 85 10 [1,5,0,8,0,0,3,0,4,7,2] [] [] t64821 = true := by
  dsimp only [t64821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102772_ok,t102773_ok,t102774_ok,t102775_ok,t102776_ok]
  decide +kernel
def t64820 : CertTree := (.conflictDup 4 6 8 11)
theorem t64820_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,3,0,4,9,2] [] [] t64820 = true := by
  decide +kernel
def t64819 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t64819_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,3,9,4,0,2] [] [] t64819 = true := by
  decide +kernel
def t64818 : CertTree := (.advance 5 7 t102771)
theorem t64818_ok : checkTreeNode 12 85 10 [1,5,0,9,8,7,3,0,4,0,2] [] [] t64818 = true := by
  dsimp only [t64818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102771_ok]
  decide +kernel
def t64817 : CertTree := (.conflictDup 0 3 4 6)
theorem t64817_ok : checkTreeNode 12 85 10 [1,5,9,0,8,7,3,0,4,0,2] [] [] t64817 = true := by
  decide +kernel
def t64816 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64816_ok : checkTreeNode 12 85 10 [1,5,0,0,8,7,3,0,4,0,2] [9] [] t64816 = true := by
  decide +kernel
def t64815 : CertTree := (.advance 5 7 t102770)
theorem t64815_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,3,0,4,9,2] [] [] t64815 = true := by
  dsimp only [t64815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102770_ok]
  decide +kernel
def t64814 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64814_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,3,9,4,0,2] [] [] t64814 = true := by
  decide +kernel
def t64813 : CertTree := (.advance 5 7 t102769)
theorem t64813_ok : checkTreeNode 12 85 10 [1,5,0,8,9,7,3,0,4,0,2] [] [] t64813 = true := by
  dsimp only [t64813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102769_ok]
  decide +kernel
def t64812 : CertTree := (.dual 4 [(1,p 0xb96a49325071e2948)] [])
theorem t64812_ok : checkTreeNode 12 85 10 [1,5,9,8,0,7,3,0,4,0,2] [] [] t64812 = true := by
  decide +kernel
def t64811 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64811_ok : checkTreeNode 12 85 10 [1,5,0,8,0,7,3,0,4,0,2] [9] [] t64811 = true := by
  decide +kernel
def t64810 : CertTree := (.conflictDup 1 3 8 10)
theorem t64810_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,3,0,4,9,2] [] [] t64810 = true := by
  decide +kernel
def t64809 : CertTree := (.conflictDup 1 3 7 9)
theorem t64809_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,3,9,4,0,2] [] [] t64809 = true := by
  decide +kernel
def t64808 : CertTree := (.advance 5 7 t102768)
theorem t64808_ok : checkTreeNode 12 85 10 [1,5,8,0,9,7,3,0,4,0,2] [] [] t64808 = true := by
  dsimp only [t64808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102768_ok]
  decide +kernel
def t64807 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64807_ok : checkTreeNode 12 85 10 [1,5,8,9,0,7,3,0,4,0,2] [] [] t64807 = true := by
  decide +kernel
def t64806 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t64806_ok : checkTreeNode 12 85 10 [1,5,8,0,0,7,3,0,4,0,2] [9] [] t64806 = true := by
  decide +kernel
def t64805 : CertTree := (.conflictDup 6 8 8 10)
theorem t64805_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,3,9,4,8,2] [] [] t64805 = true := by
  decide +kernel
def t64804 : CertTree := (.conflictDup 5 7 8 10)
theorem t64804_ok : checkTreeNode 12 85 10 [1,5,0,0,7,9,3,0,4,8,2] [] [] t64804 = true := by
  decide +kernel
def t64803 : CertTree := (.advance 9 11 t102767)
theorem t64803_ok : checkTreeNode 12 85 10 [1,5,0,9,7,0,3,0,4,8,2] [] [] t64803 = true := by
  dsimp only [t64803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102767_ok]
  decide +kernel
def t64802 : CertTree := (.conflictDup 1 3 8 11)
theorem t64802_ok : checkTreeNode 12 85 10 [1,5,9,0,7,0,3,0,4,8,2] [] [] t64802 = true := by
  decide +kernel
def t64801 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t64801_ok : checkTreeNode 12 85 10 [1,5,0,0,7,0,3,0,4,8,2] [9] [] t64801 = true := by
  decide +kernel
def t64800 : CertTree := (.conflictDup 5 7 9 11)
theorem t64800_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,3,0,4,9,2] [] [] t64800 = true := by
  decide +kernel
def t64799 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t64799_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,3,9,4,0,2] [] [] t64799 = true := by
  decide +kernel
def t64798 : CertTree := (.branch false t102763 [(2,t102764),(7,t102765),(9,t102766)])
theorem t64798_ok : checkTreeNode 12 85 10 [1,5,0,9,7,8,3,0,4,0,2] [] [] t64798 = true := by
  dsimp only [t64798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102763_ok,t102764_ok,t102765_ok,t102766_ok]
  decide +kernel
def t64797 : CertTree := (.conflictDup 0 3 4 6)
theorem t64797_ok : checkTreeNode 12 85 10 [1,5,9,0,7,8,3,0,4,0,2] [] [] t64797 = true := by
  decide +kernel
def t64796 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t64796_ok : checkTreeNode 12 85 10 [1,5,0,0,7,8,3,0,4,0,2] [9] [] t64796 = true := by
  decide +kernel
def t64795 : CertTree := (.conflictDup 3 5 8 11)
theorem t64795_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,3,0,4,9,2] [] [] t64795 = true := by
  decide +kernel
def t64794 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t64794_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,3,9,4,0,2] [] [] t64794 = true := by
  decide +kernel
def t64793 : CertTree := (.branch false t102759 [(2,t102760),(7,t102761),(9,t102762)])
theorem t64793_ok : checkTreeNode 12 85 10 [1,5,0,8,7,9,3,0,4,0,2] [] [] t64793 = true := by
  dsimp only [t64793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102759_ok,t102760_ok,t102761_ok,t102762_ok]
  decide +kernel
def t64792 : CertTree := (.conflictDup 0 3 3 5)
theorem t64792_ok : checkTreeNode 12 85 10 [1,5,9,8,7,0,3,0,4,0,2] [] [] t64792 = true := by
  decide +kernel
def t64791 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64791_ok : checkTreeNode 12 85 10 [1,5,0,8,7,0,3,0,4,0,2] [9] [] t64791 = true := by
  decide +kernel
def t64790 : CertTree := (.conflictDup 1 3 8 10)
theorem t64790_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,3,0,4,9,2] [] [] t64790 = true := by
  decide +kernel
def t64789 : CertTree := (.conflictDup 1 3 7 9)
theorem t64789_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,3,9,4,0,2] [] [] t64789 = true := by
  decide +kernel
def t64788 : CertTree := (.branch false t102755 [(3,t102756),(7,t102757),(9,t102758)])
theorem t64788_ok : checkTreeNode 12 85 10 [1,5,8,0,7,9,3,0,4,0,2] [] [] t64788 = true := by
  dsimp only [t64788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102755_ok,t102756_ok,t102757_ok,t102758_ok]
  decide +kernel
def t64787 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64787_ok : checkTreeNode 12 85 10 [1,5,8,9,7,0,3,0,4,0,2] [] [] t64787 = true := by
  decide +kernel
def t64786 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64786_ok : checkTreeNode 12 85 10 [1,5,8,0,7,0,3,0,4,0,2] [9] [] t64786 = true := by
  decide +kernel
def t64785 : CertTree := (.conflictDup 6 8 8 10)
theorem t64785_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,3,9,4,8,2] [] [] t64785 = true := by
  decide +kernel
def t64784 : CertTree := (.conflictDup 5 7 8 10)
theorem t64784_ok : checkTreeNode 12 85 10 [1,5,0,7,0,9,3,0,4,8,2] [] [] t64784 = true := by
  decide +kernel
def t64783 : CertTree := (.advance 9 11 t102754)
theorem t64783_ok : checkTreeNode 12 85 10 [1,5,0,7,9,0,3,0,4,8,2] [] [] t64783 = true := by
  dsimp only [t64783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102754_ok]
  decide +kernel
def t64782 : CertTree := (.conflictDup 1 3 8 11)
theorem t64782_ok : checkTreeNode 12 85 10 [1,5,9,7,0,0,3,0,4,8,2] [] [] t64782 = true := by
  decide +kernel
def t64781 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t64781_ok : checkTreeNode 12 85 10 [1,5,0,7,0,0,3,0,4,8,2] [9] [] t64781 = true := by
  decide +kernel
def t64780 : CertTree := (.conflictDup 5 7 9 11)
theorem t64780_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,3,0,4,9,2] [] [] t64780 = true := by
  decide +kernel
def t64779 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t64779_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,3,9,4,0,2] [] [] t64779 = true := by
  decide +kernel
def t64778 : CertTree := (.branch false t102750 [(2,t102751),(7,t102752),(9,t102753)])
theorem t64778_ok : checkTreeNode 12 85 10 [1,5,0,7,9,8,3,0,4,0,2] [] [] t64778 = true := by
  dsimp only [t64778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102750_ok,t102751_ok,t102752_ok,t102753_ok]
  decide +kernel
def t64777 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64777_ok : checkTreeNode 12 85 10 [1,5,9,7,0,8,3,0,4,0,2] [] [] t64777 = true := by
  decide +kernel
def t64776 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t64776_ok : checkTreeNode 12 85 10 [1,5,0,7,0,8,3,0,4,0,2] [9] [] t64776 = true := by
  decide +kernel
def t64775 : CertTree := (.conflictDup 3 5 8 11)
theorem t64775_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,3,0,4,9,2] [] [] t64775 = true := by
  decide +kernel
def t64774 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c931431882c518828c2)] [])
theorem t64774_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,3,9,4,0,2] [] [] t64774 = true := by
  decide +kernel
def t64773 : CertTree := (.branch false t102746 [(2,t102747),(7,t102748),(9,t102749)])
theorem t64773_ok : checkTreeNode 12 85 10 [1,5,0,7,8,9,3,0,4,0,2] [] [] t64773 = true := by
  dsimp only [t64773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102746_ok,t102747_ok,t102748_ok,t102749_ok]
  decide +kernel
def t64772 : CertTree := (.conflictDup 0 3 3 5)
theorem t64772_ok : checkTreeNode 12 85 10 [1,5,9,7,8,0,3,0,4,0,2] [] [] t64772 = true := by
  decide +kernel
def t64771 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t64771_ok : checkTreeNode 12 85 10 [1,5,0,7,8,0,3,0,4,0,2] [9] [] t64771 = true := by
  decide +kernel
def t64770 : CertTree := (.conflictDup 5 7 9 11)
theorem t64770_ok : checkTreeNode 12 85 10 [1,5,7,0,0,8,3,0,4,9,2] [] [] t64770 = true := by
  decide +kernel
def t64769 : CertTree := (.conflictDup 0 3 7 9)
theorem t64769_ok : checkTreeNode 12 85 10 [1,5,7,0,0,8,3,9,4,0,2] [] [] t64769 = true := by
  decide +kernel
def t64768 : CertTree := (.branch false t102742 [(3,t102743),(7,t102744),(9,t102745)])
theorem t64768_ok : checkTreeNode 12 85 10 [1,5,7,0,9,8,3,0,4,0,2] [] [] t64768 = true := by
  dsimp only [t64768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t102742_ok,t102743_ok,t102744_ok,t102745_ok]
  decide +kernel
def t64767 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t64767_ok : checkTreeNode 12 85 10 [1,5,7,9,0,8,3,0,4,0,2] [] [] t64767 = true := by
  decide +kernel
def t64766 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t64766_ok : checkTreeNode 12 85 10 [1,5,7,0,0,8,3,0,4,0,2] [9] [] t64766 = true := by
  decide +kernel
def t64765 : CertTree := (.conflictDup 0 3 8 10)
theorem t64765_ok : checkTreeNode 12 85 10 [1,5,7,0,8,0,3,0,4,9,2] [] [] t64765 = true := by
  decide +kernel
def t64764 : CertTree := (.conflictDup 0 3 7 9)
theorem t64764_ok : checkTreeNode 12 85 10 [1,5,7,0,8,0,3,9,4,0,2] [] [] t64764 = true := by
  decide +kernel
def t64763 : CertTree := (.conflictDup 1 3 5 7)
theorem t64763_ok : checkTreeNode 12 85 10 [1,5,7,0,8,9,3,0,4,0,2] [] [] t64763 = true := by
  decide +kernel
def t64762 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a)] [])
theorem t64762_ok : checkTreeNode 12 85 10 [1,5,7,9,8,0,3,0,4,0,2] [] [] t64762 = true := by
  decide +kernel
def t64761 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t64761_ok : checkTreeNode 12 85 10 [1,5,7,0,8,0,3,0,4,0,2] [9] [] t64761 = true := by
  decide +kernel
def t34718 : CertTree := (.branch false t64834 [(1,t64835),(3,t64836),(5,t64837),(7,t64838)])
theorem t34718_ok : checkTreeNode 12 85 9 [1,0,5,0,7,0,3,0,4,6,2] [] [] t34718 = true := by
  dsimp only [t34718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64834_ok,t64835_ok,t64836_ok,t64837_ok,t64838_ok]
  decide +kernel
def t34717 : CertTree := (.conflictDup 2 4 8 10)
theorem t34717_ok : checkTreeNode 12 85 9 [1,0,5,7,0,6,3,0,4,8,2] [] [] t34717 = true := by
  decide +kernel
def t34716 : CertTree := (.conflictDup 2 4 7 9)
theorem t34716_ok : checkTreeNode 12 85 9 [1,0,5,7,0,6,3,8,4,0,2] [] [] t34716 = true := by
  decide +kernel
def t34715 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34715_ok : checkTreeNode 12 85 9 [1,0,5,7,8,6,3,0,4,0,2] [] [] t34715 = true := by
  decide +kernel
def t34714 : CertTree := (.conflictDup 0 2 5 7)
theorem t34714_ok : checkTreeNode 12 85 9 [1,8,5,7,0,6,3,0,4,0,2] [] [] t34714 = true := by
  decide +kernel
def t34713 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34713_ok : checkTreeNode 12 85 9 [1,0,5,7,0,6,3,0,4,0,2] [8] [] t34713 = true := by
  decide +kernel
def t34712 : CertTree := (.advance 5 7 t64833)
theorem t34712_ok : checkTreeNode 12 85 9 [1,7,5,0,0,6,3,0,4,0,2] [] [] t34712 = true := by
  dsimp only [t34712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64833_ok]
  decide +kernel
def t34711 : CertTree := (.conflictDup 6 8 8 10)
theorem t34711_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,3,8,4,7,2] [] [] t34711 = true := by
  decide +kernel
def t34710 : CertTree := (.conflictDup 5 7 8 10)
theorem t34710_ok : checkTreeNode 12 85 9 [1,0,5,0,6,8,3,0,4,7,2] [] [] t34710 = true := by
  decide +kernel
def t34709 : CertTree := (.conflictDup 2 4 8 11)
theorem t34709_ok : checkTreeNode 12 85 9 [1,0,5,8,6,0,3,0,4,7,2] [] [] t34709 = true := by
  decide +kernel
def t34708 : CertTree := (.conflictDup 0 2 9 11)
theorem t34708_ok : checkTreeNode 12 85 9 [1,8,5,0,6,0,3,0,4,7,2] [] [] t34708 = true := by
  decide +kernel
def t34707 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t34707_ok : checkTreeNode 12 85 9 [1,0,5,0,6,0,3,0,4,7,2] [8] [] t34707 = true := by
  decide +kernel
def t34706 : CertTree := (.branch false t64828 [(3,t64829),(5,t64830),(7,t64831),(9,t64832)])
theorem t34706_ok : checkTreeNode 12 85 9 [1,7,5,0,6,0,3,0,4,0,2] [] [] t34706 = true := by
  dsimp only [t34706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64828_ok,t64829_ok,t64830_ok,t64831_ok,t64832_ok]
  decide +kernel
def t34705 : CertTree := (.conflictDup 5 7 9 11)
theorem t34705_ok : checkTreeNode 12 85 9 [1,0,5,6,0,7,3,0,4,8,2] [] [] t34705 = true := by
  decide +kernel
def t34704 : CertTree := (.conflictDup 2 4 6 8)
theorem t34704_ok : checkTreeNode 12 85 9 [1,0,5,6,0,7,3,8,4,0,2] [] [] t34704 = true := by
  decide +kernel
def t34703 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t34703_ok : checkTreeNode 12 85 9 [1,0,5,6,8,7,3,0,4,0,2] [] [] t34703 = true := by
  decide +kernel
def t34702 : CertTree := (.dual 10000 [(476,p 0xb96a497250712830f18a40c51852882942),(476,p 0x172d49264a0e21061e3148),(596,p 0x172d4926420e21061a2948),(119,p 0x2e5a9225081a2948),(595,p 0xb96a489420314a)] [])
theorem t34702_ok : checkTreeNode 12 85 9 [1,8,5,6,0,7,3,0,4,0,2] [] [] t34702 = true := by
  decide +kernel
def t34701 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t34701_ok : checkTreeNode 12 85 9 [1,0,5,6,0,7,3,0,4,0,2] [8] [] t34701 = true := by
  decide +kernel
def t34700 : CertTree := (.conflictDup 0 3 8 10)
theorem t34700_ok : checkTreeNode 12 85 9 [1,6,5,0,0,0,3,0,4,8,2] [] [] t34700 = true := by
  decide +kernel
def t34699 : CertTree := (.conflictDup 0 3 7 9)
theorem t34699_ok : checkTreeNode 12 85 9 [1,6,5,0,0,0,3,8,4,0,2] [] [] t34699 = true := by
  decide +kernel
def t34698 : CertTree := (.conflictDup 1 3 5 7)
theorem t34698_ok : checkTreeNode 12 85 9 [1,6,5,0,0,8,3,0,4,0,2] [] [] t34698 = true := by
  decide +kernel
def t34697 : CertTree := (.branch false t64823 [(3,t64824),(5,t64825),(7,t64826),(9,t64827)])
theorem t34697_ok : checkTreeNode 12 85 9 [1,6,5,0,8,0,3,0,4,0,2] [] [] t34697 = true := by
  dsimp only [t34697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64823_ok,t64824_ok,t64825_ok,t64826_ok,t64827_ok]
  decide +kernel
def t34696 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34696_ok : checkTreeNode 12 85 9 [1,6,5,8,0,0,3,0,4,0,2] [] [] t34696 = true := by
  decide +kernel
def t34695 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t34695_ok : checkTreeNode 12 85 9 [1,6,5,0,0,0,3,0,4,0,2] [8] [] t34695 = true := by
  decide +kernel
def t34694 : CertTree := (.conflictDup 6 8 8 10)
theorem t34694_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,8,4,7,2] [] [] t34694 = true := by
  decide +kernel
def t34693 : CertTree := (.conflictDup 5 7 8 10)
theorem t34693_ok : checkTreeNode 12 85 9 [1,5,0,0,0,8,3,0,4,7,2] [] [] t34693 = true := by
  decide +kernel
def t34692 : CertTree := (.advance 9 11 t64822)
theorem t34692_ok : checkTreeNode 12 85 9 [1,5,0,0,8,0,3,0,4,7,2] [] [] t34692 = true := by
  dsimp only [t34692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64822_ok]
  decide +kernel
def t34691 : CertTree := (.advance 9 11 t64821)
theorem t34691_ok : checkTreeNode 12 85 9 [1,5,0,8,0,0,3,0,4,7,2] [] [] t34691 = true := by
  dsimp only [t34691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64821_ok]
  decide +kernel
def t34690 : CertTree := (.conflictDup 1 3 8 11)
theorem t34690_ok : checkTreeNode 12 85 9 [1,5,8,0,0,0,3,0,4,7,2] [] [] t34690 = true := by
  decide +kernel
def t34689 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t34689_ok : checkTreeNode 12 85 9 [1,5,0,0,0,0,3,0,4,7,2] [8] [] t34689 = true := by
  decide +kernel
def t34688 : CertTree := (.conflictDup 5 7 9 11)
theorem t34688_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,3,0,4,8,2] [] [] t34688 = true := by
  decide +kernel
def t34687 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t34687_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,3,8,4,0,2] [] [] t34687 = true := by
  decide +kernel
def t34686 : CertTree := (.branch false t64816 [(2,t64817),(3,t64818),(7,t64819),(9,t64820)])
theorem t34686_ok : checkTreeNode 12 85 9 [1,5,0,0,8,7,3,0,4,0,2] [] [] t34686 = true := by
  dsimp only [t34686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64816_ok,t64817_ok,t64818_ok,t64819_ok,t64820_ok]
  decide +kernel
def t34685 : CertTree := (.branch false t64811 [(2,t64812),(4,t64813),(7,t64814),(9,t64815)])
theorem t34685_ok : checkTreeNode 12 85 9 [1,5,0,8,0,7,3,0,4,0,2] [] [] t34685 = true := by
  dsimp only [t34685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64811_ok,t64812_ok,t64813_ok,t64814_ok,t64815_ok]
  decide +kernel
def t34684 : CertTree := (.branch false t64806 [(3,t64807),(4,t64808),(7,t64809),(9,t64810)])
theorem t34684_ok : checkTreeNode 12 85 9 [1,5,8,0,0,7,3,0,4,0,2] [] [] t34684 = true := by
  dsimp only [t34684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64806_ok,t64807_ok,t64808_ok,t64809_ok,t64810_ok]
  decide +kernel
def t34683 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t34683_ok : checkTreeNode 12 85 9 [1,5,0,0,0,7,3,0,4,0,2] [8] [] t34683 = true := by
  decide +kernel
def t34682 : CertTree := (.branch false t64801 [(2,t64802),(3,t64803),(5,t64804),(7,t64805)])
theorem t34682_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,3,0,4,8,2] [] [] t34682 = true := by
  dsimp only [t34682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64801_ok,t64802_ok,t64803_ok,t64804_ok,t64805_ok]
  decide +kernel
def t34681 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cb92629134518828c2),(131,p 0x172d4916a40b51c992628f34518828c2),(307,p 0x172d4916a40b51c990628f34518828c2),(88,p 0x172d4916a40b51c990628f2c418820c2),(132,p 0x172d4916a40b51c990628d2c418820c2),(350,p 0x172d4916a40b51c88e628b2c418820c2),(132,p 0x172d4916a40b51c88e628b24318818c2)] [])
theorem t34681_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,3,8,4,0,2] [] [] t34681 = true := by
  decide +kernel
def t34680 : CertTree := (.branch false t64796 [(2,t64797),(3,t64798),(7,t64799),(9,t64800)])
theorem t34680_ok : checkTreeNode 12 85 9 [1,5,0,0,7,8,3,0,4,0,2] [] [] t34680 = true := by
  dsimp only [t34680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64796_ok,t64797_ok,t64798_ok,t64799_ok,t64800_ok]
  decide +kernel
def t34679 : CertTree := (.branch false t64791 [(2,t64792),(5,t64793),(7,t64794),(9,t64795)])
theorem t34679_ok : checkTreeNode 12 85 9 [1,5,0,8,7,0,3,0,4,0,2] [] [] t34679 = true := by
  dsimp only [t34679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64791_ok,t64792_ok,t64793_ok,t64794_ok,t64795_ok]
  decide +kernel
def t34678 : CertTree := (.branch false t64786 [(3,t64787),(5,t64788),(7,t64789),(9,t64790)])
theorem t34678_ok : checkTreeNode 12 85 9 [1,5,8,0,7,0,3,0,4,0,2] [] [] t34678 = true := by
  dsimp only [t34678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64786_ok,t64787_ok,t64788_ok,t64789_ok,t64790_ok]
  decide +kernel
def t34677 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t34677_ok : checkTreeNode 12 85 9 [1,5,0,0,7,0,3,0,4,0,2] [8] [] t34677 = true := by
  decide +kernel
def t34676 : CertTree := (.branch false t64781 [(2,t64782),(4,t64783),(5,t64784),(7,t64785)])
theorem t34676_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,3,0,4,8,2] [] [] t34676 = true := by
  dsimp only [t34676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64781_ok,t64782_ok,t64783_ok,t64784_ok,t64785_ok]
  decide +kernel
def t34675 : CertTree := (.dual 10001 [(88,p 0x172d4916a40b51cba6414834518828c2),(131,p 0x172d4916a40b51c9a6394834518828c2),(307,p 0x172d4916a40b51c9a2394834518828c2),(88,p 0x172d4916a40b51c9a239482c418820c2),(132,p 0x172d4916a40b51c9a231482c418820c2),(350,p 0x172d4916a40b51c89e29482c418820c2),(132,p 0x172d4916a40b51c89e294824318818c2)] [])
theorem t34675_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,3,8,4,0,2] [] [] t34675 = true := by
  decide +kernel
def t34674 : CertTree := (.branch false t64776 [(2,t64777),(4,t64778),(7,t64779),(9,t64780)])
theorem t34674_ok : checkTreeNode 12 85 9 [1,5,0,7,0,8,3,0,4,0,2] [] [] t34674 = true := by
  dsimp only [t34674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64776_ok,t64777_ok,t64778_ok,t64779_ok,t64780_ok]
  decide +kernel
def t34673 : CertTree := (.branch false t64771 [(2,t64772),(5,t64773),(7,t64774),(9,t64775)])
theorem t34673_ok : checkTreeNode 12 85 9 [1,5,0,7,8,0,3,0,4,0,2] [] [] t34673 = true := by
  dsimp only [t34673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64771_ok,t64772_ok,t64773_ok,t64774_ok,t64775_ok]
  decide +kernel
def t34672 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34672_ok : checkTreeNode 12 85 9 [1,5,8,7,0,0,3,0,4,0,2] [] [] t34672 = true := by
  decide +kernel
def t34671 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t34671_ok : checkTreeNode 12 85 9 [1,5,0,7,0,0,3,0,4,0,2] [8] [] t34671 = true := by
  decide +kernel
def t34670 : CertTree := (.conflictDup 1 3 8 10)
theorem t34670_ok : checkTreeNode 12 85 9 [1,5,7,0,0,0,3,0,4,8,2] [] [] t34670 = true := by
  decide +kernel
def t34669 : CertTree := (.conflictDup 1 3 7 9)
theorem t34669_ok : checkTreeNode 12 85 9 [1,5,7,0,0,0,3,8,4,0,2] [] [] t34669 = true := by
  decide +kernel
def t34668 : CertTree := (.branch false t64766 [(3,t64767),(4,t64768),(7,t64769),(9,t64770)])
theorem t34668_ok : checkTreeNode 12 85 9 [1,5,7,0,0,8,3,0,4,0,2] [] [] t34668 = true := by
  dsimp only [t34668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64766_ok,t64767_ok,t64768_ok,t64769_ok,t64770_ok]
  decide +kernel
def t34667 : CertTree := (.branch false t64761 [(3,t64762),(5,t64763),(7,t64764),(9,t64765)])
theorem t34667_ok : checkTreeNode 12 85 9 [1,5,7,0,8,0,3,0,4,0,2] [] [] t34667 = true := by
  dsimp only [t34667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64761_ok,t64762_ok,t64763_ok,t64764_ok,t64765_ok]
  decide +kernel
def t34666 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t34666_ok : checkTreeNode 12 85 9 [1,5,7,8,0,0,3,0,4,0,2] [] [] t34666 = true := by
  decide +kernel
def t34665 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t34665_ok : checkTreeNode 12 85 9 [1,5,7,0,0,0,3,0,4,0,2] [8] [] t34665 = true := by
  decide +kernel
def t17553 : CertTree := (.conflictDup 6 8 8 10)
theorem t17553_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,7,4,6,2] [] [] t17553 = true := by
  decide +kernel
def t17552 : CertTree := (.conflictDup 5 7 8 10)
theorem t17552_ok : checkTreeNode 12 85 8 [1,0,5,0,0,7,3,0,4,6,2] [] [] t17552 = true := by
  decide +kernel
def t17551 : CertTree := (.advance 9 11 t34718)
theorem t17551_ok : checkTreeNode 12 85 8 [1,0,5,0,7,0,3,0,4,6,2] [] [] t17551 = true := by
  dsimp only [t17551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34718_ok]
  decide +kernel
def t17550 : CertTree := (.conflictDup 2 4 8 11)
theorem t17550_ok : checkTreeNode 12 85 8 [1,0,5,7,0,0,3,0,4,6,2] [] [] t17550 = true := by
  decide +kernel
def t17549 : CertTree := (.conflictDup 0 2 9 11)
theorem t17549_ok : checkTreeNode 12 85 8 [1,7,5,0,0,0,3,0,4,6,2] [] [] t17549 = true := by
  decide +kernel
def t17548 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t17548_ok : checkTreeNode 12 85 8 [1,0,5,0,0,0,3,0,4,6,2] [7] [] t17548 = true := by
  decide +kernel
def t17547 : CertTree := (.conflictDup 5 7 9 11)
theorem t17547_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,3,0,4,7,2] [] [] t17547 = true := by
  decide +kernel
def t17546 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t17546_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,3,7,4,0,2] [] [] t17546 = true := by
  decide +kernel
def t17545 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17545_ok : checkTreeNode 12 85 8 [1,0,5,0,7,6,3,0,4,0,2] [] [] t17545 = true := by
  decide +kernel
def t17544 : CertTree := (.branch false t34713 [(1,t34714),(4,t34715),(7,t34716),(9,t34717)])
theorem t17544_ok : checkTreeNode 12 85 8 [1,0,5,7,0,6,3,0,4,0,2] [] [] t17544 = true := by
  dsimp only [t17544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34713_ok,t34714_ok,t34715_ok,t34716_ok,t34717_ok]
  decide +kernel
def t17543 : CertTree := (.advance 0 2 t34712)
theorem t17543_ok : checkTreeNode 12 85 8 [1,7,5,0,0,6,3,0,4,0,2] [] [] t17543 = true := by
  dsimp only [t17543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34712_ok]
  decide +kernel
def t17542 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t17542_ok : checkTreeNode 12 85 8 [1,0,5,0,0,6,3,0,4,0,2] [7] [] t17542 = true := by
  decide +kernel
def t17541 : CertTree := (.branch false t34707 [(1,t34708),(3,t34709),(5,t34710),(7,t34711)])
theorem t17541_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,3,0,4,7,2] [] [] t17541 = true := by
  dsimp only [t17541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34707_ok,t34708_ok,t34709_ok,t34710_ok,t34711_ok]
  decide +kernel
def t17540 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t17540_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,3,7,4,0,2] [] [] t17540 = true := by
  decide +kernel
def t17539 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t17539_ok : checkTreeNode 12 85 8 [1,0,5,0,6,7,3,0,4,0,2] [] [] t17539 = true := by
  decide +kernel
def t17538 : CertTree := (.dual 8 [(1,p 0x172d492e5a0e3c731439881cc3162882)] [])
theorem t17538_ok : checkTreeNode 12 85 8 [1,0,5,7,6,0,3,0,4,0,2] [] [] t17538 = true := by
  decide +kernel
def t17537 : CertTree := (.advance 0 2 t34706)
theorem t17537_ok : checkTreeNode 12 85 8 [1,7,5,0,6,0,3,0,4,0,2] [] [] t17537 = true := by
  dsimp only [t17537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34706_ok]
  decide +kernel
def t17536 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t17536_ok : checkTreeNode 12 85 8 [1,0,5,0,6,0,3,0,4,0,2] [7] [] t17536 = true := by
  decide +kernel
def t17535 : CertTree := (.conflictDup 2 4 8 10)
theorem t17535_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,3,0,4,7,2] [] [] t17535 = true := by
  decide +kernel
def t17534 : CertTree := (.conflictDup 2 4 7 9)
theorem t17534_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,3,7,4,0,2] [] [] t17534 = true := by
  decide +kernel
def t17533 : CertTree := (.branch false t34701 [(1,t34702),(4,t34703),(7,t34704),(9,t34705)])
theorem t17533_ok : checkTreeNode 12 85 8 [1,0,5,6,0,7,3,0,4,0,2] [] [] t17533 = true := by
  dsimp only [t17533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34701_ok,t34702_ok,t34703_ok,t34704_ok,t34705_ok]
  decide +kernel
def t17532 : CertTree := (.dual 10002 [(667,p 0x172d492e5a0e4c8314398818c3162882),(83,p 0x5cb524b96838f1cc5162882),(1000,p 0x5cb524890838f18c50e1882)] [])
theorem t17532_ok : checkTreeNode 12 85 8 [1,0,5,6,7,0,3,0,4,0,2] [] [] t17532 = true := by
  decide +kernel
def t17531 : CertTree := (.dual 10001 [(714,p 0x5cb524b9283913c62902946),(715,p 0x5cb52499283913c52902946),(714,p 0x2e5a9244841c79a2948)] [])
theorem t17531_ok : checkTreeNode 12 85 8 [1,7,5,6,0,0,3,0,4,0,2] [] [] t17531 = true := by
  decide +kernel
def t17530 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394818a3162882),(1,p 0x2e5a925c941c89e314814a3122082),(2,p 0x172d492e420e44f18a4122082),(3,p 0x172d4922420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t17530_ok : checkTreeNode 12 85 8 [1,0,5,6,0,0,3,0,4,0,2] [7] [] t17530 = true := by
  decide +kernel
def t17529 : CertTree := (.branch false t34695 [(3,t34696),(4,t34697),(5,t34698),(7,t34699),(9,t34700)])
theorem t17529_ok : checkTreeNode 12 85 8 [1,6,5,0,0,0,3,0,4,0,2] [] [] t17529 = true := by
  dsimp only [t17529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34695_ok,t34696_ok,t34697_ok,t34698_ok,t34699_ok,t34700_ok]
  decide +kernel
def t17528 : CertTree := (.branch false t34689 [(2,t34690),(3,t34691),(4,t34692),(5,t34693),(7,t34694)])
theorem t17528_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,0,4,7,2] [] [] t17528 = true := by
  dsimp only [t17528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34689_ok,t34690_ok,t34691_ok,t34692_ok,t34693_ok,t34694_ok]
  decide +kernel
def t17527 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t17527_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,7,4,0,2] [] [] t17527 = true := by
  decide +kernel
def t17526 : CertTree := (.branch false t34683 [(2,t34684),(3,t34685),(4,t34686),(7,t34687),(9,t34688)])
theorem t17526_ok : checkTreeNode 12 85 8 [1,5,0,0,0,7,3,0,4,0,2] [] [] t17526 = true := by
  dsimp only [t17526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34683_ok,t34684_ok,t34685_ok,t34686_ok,t34687_ok,t34688_ok]
  decide +kernel
def t17525 : CertTree := (.branch false t34677 [(2,t34678),(3,t34679),(5,t34680),(7,t34681),(9,t34682)])
theorem t17525_ok : checkTreeNode 12 85 8 [1,5,0,0,7,0,3,0,4,0,2] [] [] t17525 = true := by
  dsimp only [t17525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34677_ok,t34678_ok,t34679_ok,t34680_ok,t34681_ok,t34682_ok]
  decide +kernel
def t17524 : CertTree := (.branch false t34671 [(2,t34672),(4,t34673),(5,t34674),(7,t34675),(9,t34676)])
theorem t17524_ok : checkTreeNode 12 85 8 [1,5,0,7,0,0,3,0,4,0,2] [] [] t17524 = true := by
  dsimp only [t17524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34671_ok,t34672_ok,t34673_ok,t34674_ok,t34675_ok,t34676_ok]
  decide +kernel
def t17523 : CertTree := (.branch false t34665 [(3,t34666),(4,t34667),(5,t34668),(7,t34669),(9,t34670)])
theorem t17523_ok : checkTreeNode 12 85 8 [1,5,7,0,0,0,3,0,4,0,2] [] [] t17523 = true := by
  dsimp only [t17523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34665_ok,t34666_ok,t34667_ok,t34668_ok,t34669_ok,t34670_ok]
  decide +kernel
def t17522 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t17522_ok : checkTreeNode 12 85 8 [1,5,0,0,0,0,3,0,4,0,2] [7] [] t17522 = true := by
  decide +kernel
def t8202 : CertTree := (.branch false t17548 [(1,t17549),(3,t17550),(4,t17551),(5,t17552),(7,t17553)])
theorem t8202_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,0,4,6,2] [] [] t8202 = true := by
  dsimp only [t8202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17548_ok,t17549_ok,t17550_ok,t17551_ok,t17552_ok,t17553_ok]
  decide +kernel
def t8201 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f1883162882),(1,p 0x172d4916a4113cd1483122082),(2,p 0x172d4916a4113cd1083122082),(3,p 0x2e5a923cd14840e1882),(1,p 0x5a9434b10840a1082)] [])
theorem t8201_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,6,4,0,2] [] [] t8201 = true := by
  decide +kernel
def t8200 : CertTree := (.branch false t17542 [(1,t17543),(3,t17544),(4,t17545),(7,t17546),(9,t17547)])
theorem t8200_ok : checkTreeNode 12 85 7 [1,0,5,0,0,6,3,0,4,0,2] [] [] t8200 = true := by
  dsimp only [t8200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17542_ok,t17543_ok,t17544_ok,t17545_ok,t17546_ok,t17547_ok]
  decide +kernel
def t8199 : CertTree := (.branch false t17536 [(1,t17537),(3,t17538),(5,t17539),(7,t17540),(9,t17541)])
theorem t8199_ok : checkTreeNode 12 85 7 [1,0,5,0,6,0,3,0,4,0,2] [] [] t8199 = true := by
  dsimp only [t8199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17536_ok,t17537_ok,t17538_ok,t17539_ok,t17540_ok,t17541_ok]
  decide +kernel
def t8198 : CertTree := (.branch false t17530 [(1,t17531),(4,t17532),(5,t17533),(7,t17534),(9,t17535)])
theorem t8198_ok : checkTreeNode 12 85 7 [1,0,5,6,0,0,3,0,4,0,2] [] [] t8198 = true := by
  dsimp only [t8198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17530_ok,t17531_ok,t17532_ok,t17533_ok,t17534_ok,t17535_ok]
  decide +kernel
def t8197 : CertTree := (.advance 0 2 t17529)
theorem t8197_ok : checkTreeNode 12 85 7 [1,6,5,0,0,0,3,0,4,0,2] [] [] t8197 = true := by
  dsimp only [t8197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17529_ok]
  decide +kernel
def t8196 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t8196_ok : checkTreeNode 12 85 7 [1,0,5,0,0,0,3,0,4,0,2] [6] [] t8196 = true := by
  decide +kernel
def t8195 : CertTree := (.branch false t17522 [(2,t17523),(3,t17524),(4,t17525),(5,t17526),(7,t17527),(9,t17528)])
theorem t8195_ok : checkTreeNode 12 85 7 [1,5,0,0,0,0,3,0,4,0,2] [] [] t8195 = true := by
  dsimp only [t8195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17522_ok,t17523_ok,t17524_ok,t17525_ok,t17526_ok,t17527_ok,t17528_ok]
  decide +kernel
def t3110 : CertTree := (.branch false t8196 [(1,t8197),(3,t8198),(4,t8199),(5,t8200),(7,t8201),(9,t8202)])
theorem t3110_ok : checkTreeNode 12 85 6 [1,0,5,0,0,0,3,0,4,0,2] [] [] t3110 = true := by
  dsimp only [t3110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8196_ok,t8197_ok,t8198_ok,t8199_ok,t8200_ok,t8201_ok,t8202_ok]
  decide +kernel
def t3109 : CertTree := (.advance 0 2 t8195)
theorem t3109_ok : checkTreeNode 12 85 6 [1,5,0,0,0,0,3,0,4,0,2] [] [] t3109 = true := by
  dsimp only [t3109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8195_ok]
  decide +kernel
end Pure12L85
