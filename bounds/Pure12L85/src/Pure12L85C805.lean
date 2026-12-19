import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208997 : CertTree := (.conflictDup 4 6 8 10)
theorem t208997_ok : checkTreeNode 12 85 16 [1,3,7,0,6,15,5,8,9,12,2] [] [] t208997 = true := by
  decide +kernel
def t208996 : CertTree := (.conflictDup 3 5 8 10)
theorem t208996_ok : checkTreeNode 12 85 16 [1,3,7,15,6,0,5,8,9,12,2] [] [] t208996 = true := by
  decide +kernel
def t208995 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208995_ok : checkTreeNode 12 85 16 [1,3,7,0,6,0,5,8,9,12,2] [15] [] t208995 = true := by
  decide +kernel
def t204319 : CertTree := (.branch false t208995 [(3,t208996),(5,t208997)])
theorem t204319_ok : checkTreeNode 12 85 15 [1,3,7,0,6,0,5,8,9,12,2] [] [] t204319 = true := by
  dsimp only [t204319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208995_ok,t208996_ok,t208997_ok]
  decide +kernel
def t204318 : CertTree := (.conflictDup 4 7 8 10)
theorem t204318_ok : checkTreeNode 12 85 15 [1,3,0,6,10,8,5,7,14,9,2] [] [] t204318 = true := by
  decide +kernel
def t204317 : CertTree := (.conflictDup 2 4 5 8)
theorem t204317_ok : checkTreeNode 12 85 15 [1,3,14,6,10,8,5,7,0,9,2] [] [] t204317 = true := by
  decide +kernel
def t204316 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204316_ok : checkTreeNode 12 85 15 [1,3,0,6,10,8,5,7,0,9,2] [14] [] t204316 = true := by
  decide +kernel
def t193002 : CertTree := (.advance 9 11 t204319)
theorem t193002_ok : checkTreeNode 12 85 14 [1,3,7,0,6,0,5,8,9,12,2] [] [] t193002 = true := by
  dsimp only [t193002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204319_ok]
  decide +kernel
def t193001 : CertTree := (.conflictDup 5 8 8 10)
theorem t193001_ok : checkTreeNode 12 85 14 [1,3,0,6,11,9,5,7,13,8,2] [] [] t193001 = true := by
  decide +kernel
def t193000 : CertTree := (.conflictDup 0 3 3 5)
theorem t193000_ok : checkTreeNode 12 85 14 [1,3,13,6,11,9,5,7,0,8,2] [] [] t193000 = true := by
  decide +kernel
def t192999 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192999_ok : checkTreeNode 12 85 14 [1,3,0,6,11,9,5,7,0,8,2] [13] [] t192999 = true := by
  decide +kernel
def t192998 : CertTree := (.conflictDup 3 6 7 11)
theorem t192998_ok : checkTreeNode 12 85 14 [1,3,0,6,9,13,5,7,11,8,2] [] [] t192998 = true := by
  decide +kernel
def t192997 : CertTree := (.conflictDup 2 4 8 10)
theorem t192997_ok : checkTreeNode 12 85 14 [1,3,13,6,9,0,5,7,11,8,2] [] [] t192997 = true := by
  decide +kernel
def t192996 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192996_ok : checkTreeNode 12 85 14 [1,3,0,6,9,0,5,7,11,8,2] [13] [] t192996 = true := by
  decide +kernel
def t192995 : CertTree := (.conflictDup 5 8 8 11)
theorem t192995_ok : checkTreeNode 12 85 14 [1,3,0,6,9,11,5,7,13,8,2] [] [] t192995 = true := by
  decide +kernel
def t192994 : CertTree := (.conflictDup 0 4 5 8)
theorem t192994_ok : checkTreeNode 12 85 14 [1,3,13,6,9,11,5,7,0,8,2] [] [] t192994 = true := by
  decide +kernel
def t192993 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192993_ok : checkTreeNode 12 85 14 [1,3,0,6,9,11,5,7,0,8,2] [13] [] t192993 = true := by
  decide +kernel
def t192992 : CertTree := (.conflictDup 3 6 6 10)
theorem t192992_ok : checkTreeNode 12 85 14 [1,3,0,6,10,13,5,7,8,9,2] [] [] t192992 = true := by
  decide +kernel
def t192991 : CertTree := (.conflictDup 2 4 8 11)
theorem t192991_ok : checkTreeNode 12 85 14 [1,3,13,6,10,0,5,7,8,9,2] [] [] t192991 = true := by
  decide +kernel
def t192990 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192990_ok : checkTreeNode 12 85 14 [1,3,0,6,10,0,5,7,8,9,2] [13] [] t192990 = true := by
  decide +kernel
def t192989 : CertTree := (.branch false t204316 [(2,t204317),(8,t204318)])
theorem t192989_ok : checkTreeNode 12 85 14 [1,3,0,6,10,8,5,7,0,9,2] [] [] t192989 = true := by
  dsimp only [t192989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204316_ok,t204317_ok,t204318_ok]
  decide +kernel
def t192988 : CertTree := (.conflictDup 4 6 8 11)
theorem t192988_ok : checkTreeNode 12 85 14 [1,3,0,6,8,13,5,7,10,9,2] [] [] t192988 = true := by
  decide +kernel
def t192987 : CertTree := (.conflictDup 2 4 8 10)
theorem t192987_ok : checkTreeNode 12 85 14 [1,3,13,6,8,0,5,7,10,9,2] [] [] t192987 = true := by
  decide +kernel
def t192986 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192986_ok : checkTreeNode 12 85 14 [1,3,0,6,8,0,5,7,10,9,2] [13] [] t192986 = true := by
  decide +kernel
def t192985 : CertTree := (.conflictDup 3 6 8 11)
theorem t192985_ok : checkTreeNode 12 85 14 [1,3,0,6,8,10,5,7,13,9,2] [] [] t192985 = true := by
  decide +kernel
def t192984 : CertTree := (.conflictDup 1 4 5 8)
theorem t192984_ok : checkTreeNode 12 85 14 [1,3,13,6,8,10,5,7,0,9,2] [] [] t192984 = true := by
  decide +kernel
def t192983 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192983_ok : checkTreeNode 12 85 14 [1,3,0,6,8,10,5,7,0,9,2] [13] [] t192983 = true := by
  decide +kernel
def t169756 : CertTree := (.conflictDup 6 8 9 11)
theorem t169756_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,5,9,8,12,2] [] [] t169756 = true := by
  decide +kernel
def t169755 : CertTree := (.conflictDup 5 7 7 9)
theorem t169755_ok : checkTreeNode 12 85 13 [1,3,7,0,6,12,5,9,8,0,2] [] [] t169755 = true := by
  decide +kernel
def t169754 : CertTree := (.conflictDup 1 4 6 9)
theorem t169754_ok : checkTreeNode 12 85 13 [1,3,7,12,6,0,5,9,8,0,2] [] [] t169754 = true := by
  decide +kernel
def t169753 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169753_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,5,9,8,0,2] [12] [] t169753 = true := by
  decide +kernel
def t169752 : CertTree := (.conflictDup 5 7 9 11)
theorem t169752_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,5,0,8,12,2] [] [] t169752 = true := by
  decide +kernel
def t169751 : CertTree := (.conflictDup 4 7 7 9)
theorem t169751_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,5,12,8,0,2] [] [] t169751 = true := by
  decide +kernel
def t169750 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t169750_ok : checkTreeNode 12 85 13 [1,3,7,12,6,9,5,0,8,0,2] [] [] t169750 = true := by
  decide +kernel
def t169749 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t169749_ok : checkTreeNode 12 85 13 [1,3,7,0,6,9,5,0,8,0,2] [12] [] t169749 = true := by
  decide +kernel
def t169748 : CertTree := (.advance 6 8 t193002)
theorem t169748_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,5,8,9,12,2] [] [] t169748 = true := by
  dsimp only [t169748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193002_ok]
  decide +kernel
def t169747 : CertTree := (.conflictDup 5 7 7 9)
theorem t169747_ok : checkTreeNode 12 85 13 [1,3,7,0,6,12,5,8,9,0,2] [] [] t169747 = true := by
  decide +kernel
def t169746 : CertTree := (.conflictDup 1 4 6 9)
theorem t169746_ok : checkTreeNode 12 85 13 [1,3,7,12,6,0,5,8,9,0,2] [] [] t169746 = true := by
  decide +kernel
def t169745 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c831478c41852082902),(1,p 0x5cb5245a9044731468a41842082102),(2,p 0x5cb5245a9044731468841842082102),(3,p 0x2e5a923c63142908),(1,p 0x16a5063182108)] [])
theorem t169745_ok : checkTreeNode 12 85 13 [1,3,7,0,6,0,5,8,9,0,2] [12] [] t169745 = true := by
  decide +kernel
def t169744 : CertTree := (.conflictDup 3 5 7 9)
theorem t169744_ok : checkTreeNode 12 85 13 [1,3,0,6,12,11,5,8,10,7,2] [] [] t169744 = true := by
  decide +kernel
def t169743 : CertTree := (.conflictDup 2 4 7 9)
theorem t169743_ok : checkTreeNode 12 85 13 [1,3,12,6,0,11,5,8,10,7,2] [] [] t169743 = true := by
  decide +kernel
def t169742 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169742_ok : checkTreeNode 12 85 13 [1,3,0,6,0,11,5,8,10,7,2] [12] [] t169742 = true := by
  decide +kernel
def t169741 : CertTree := (.conflictDup 3 5 8 10)
theorem t169741_ok : checkTreeNode 12 85 13 [1,3,0,6,12,10,5,8,11,7,2] [] [] t169741 = true := by
  decide +kernel
def t169740 : CertTree := (.conflictDup 2 4 8 10)
theorem t169740_ok : checkTreeNode 12 85 13 [1,3,12,6,0,10,5,8,11,7,2] [] [] t169740 = true := by
  decide +kernel
def t169739 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169739_ok : checkTreeNode 12 85 13 [1,3,0,6,0,10,5,8,11,7,2] [12] [] t169739 = true := by
  decide +kernel
def t169738 : CertTree := (.conflictDup 4 6 8 11)
theorem t169738_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,5,8,12,7,2] [] [] t169738 = true := by
  decide +kernel
def t169737 : CertTree := (.conflictDup 1 3 5 7)
theorem t169737_ok : checkTreeNode 12 85 13 [1,3,12,6,11,10,5,8,0,7,2] [] [] t169737 = true := by
  decide +kernel
def t169736 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169736_ok : checkTreeNode 12 85 13 [1,3,0,6,11,10,5,8,0,7,2] [12] [] t169736 = true := by
  decide +kernel
def t169735 : CertTree := (.conflictDup 3 6 7 11)
theorem t169735_ok : checkTreeNode 12 85 13 [1,3,0,6,10,12,5,8,11,7,2] [] [] t169735 = true := by
  decide +kernel
def t169734 : CertTree := (.conflictDup 2 4 8 10)
theorem t169734_ok : checkTreeNode 12 85 13 [1,3,12,6,10,0,5,8,11,7,2] [] [] t169734 = true := by
  decide +kernel
def t169733 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169733_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,5,8,11,7,2] [12] [] t169733 = true := by
  decide +kernel
def t169732 : CertTree := (.conflictDup 0 4 8 11)
theorem t169732_ok : checkTreeNode 12 85 13 [1,3,11,6,10,0,5,8,12,7,2] [] [] t169732 = true := by
  decide +kernel
def t169731 : CertTree := (.conflictDup 2 4 5 7)
theorem t169731_ok : checkTreeNode 12 85 13 [1,3,11,6,10,12,5,8,0,7,2] [] [] t169731 = true := by
  decide +kernel
def t169730 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t169730_ok : checkTreeNode 12 85 13 [1,3,11,6,10,0,5,8,0,7,2] [12] [] t169730 = true := by
  decide +kernel
def t169729 : CertTree := (.conflictDup 3 6 6 9)
theorem t169729_ok : checkTreeNode 12 85 13 [1,3,0,6,12,8,5,11,10,7,2] [] [] t169729 = true := by
  decide +kernel
def t169728 : CertTree := (.conflictDup 1 4 7 9)
theorem t169728_ok : checkTreeNode 12 85 13 [1,3,12,6,0,8,5,11,10,7,2] [] [] t169728 = true := by
  decide +kernel
def t169727 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169727_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,5,11,10,7,2] [12] [] t169727 = true := by
  decide +kernel
def t169726 : CertTree := (.conflictDup 4 6 8 11)
theorem t169726_ok : checkTreeNode 12 85 13 [1,3,0,6,12,8,5,10,11,7,2] [] [] t169726 = true := by
  decide +kernel
def t169725 : CertTree := (.conflictDup 2 4 8 10)
theorem t169725_ok : checkTreeNode 12 85 13 [1,3,12,6,0,8,5,10,11,7,2] [] [] t169725 = true := by
  decide +kernel
def t169724 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169724_ok : checkTreeNode 12 85 13 [1,3,0,6,0,8,5,10,11,7,2] [12] [] t169724 = true := by
  decide +kernel
def t169723 : CertTree := (.conflictDup 4 6 8 10)
theorem t169723_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,5,10,12,7,2] [] [] t169723 = true := by
  decide +kernel
def t169722 : CertTree := (.conflictDup 1 3 6 8)
theorem t169722_ok : checkTreeNode 12 85 13 [1,3,12,6,11,8,5,10,0,7,2] [] [] t169722 = true := by
  decide +kernel
def t169721 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169721_ok : checkTreeNode 12 85 13 [1,3,0,6,11,8,5,10,0,7,2] [12] [] t169721 = true := by
  decide +kernel
def t169720 : CertTree := (.conflictDup 5 7 8 10)
theorem t169720_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,5,11,10,7,2] [] [] t169720 = true := by
  decide +kernel
def t169719 : CertTree := (.conflictDup 0 5 7 11)
theorem t169719_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,5,11,10,7,2] [] [] t169719 = true := by
  decide +kernel
def t169718 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169718_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,5,11,10,7,2] [12] [] t169718 = true := by
  decide +kernel
def t169717 : CertTree := (.conflictDup 4 6 8 11)
theorem t169717_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,5,10,11,7,2] [] [] t169717 = true := by
  decide +kernel
def t169716 : CertTree := (.conflictDup 2 4 8 10)
theorem t169716_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,5,10,11,7,2] [] [] t169716 = true := by
  decide +kernel
def t169715 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169715_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,5,10,11,7,2] [12] [] t169715 = true := by
  decide +kernel
def t169714 : CertTree := (.conflictDup 4 6 8 10)
theorem t169714_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,5,10,12,7,2] [] [] t169714 = true := by
  decide +kernel
def t169713 : CertTree := (.conflictDup 1 3 6 8)
theorem t169713_ok : checkTreeNode 12 85 13 [1,3,12,6,8,11,5,10,0,7,2] [] [] t169713 = true := by
  decide +kernel
def t169712 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169712_ok : checkTreeNode 12 85 13 [1,3,0,6,8,11,5,10,0,7,2] [12] [] t169712 = true := by
  decide +kernel
def t169711 : CertTree := (.conflictDup 4 7 7 9)
theorem t169711_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,5,11,12,7,2] [] [] t169711 = true := by
  decide +kernel
def t169710 : CertTree := (.conflictDup 0 3 6 8)
theorem t169710_ok : checkTreeNode 12 85 13 [1,3,12,6,8,10,5,11,0,7,2] [] [] t169710 = true := by
  decide +kernel
def t169709 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169709_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,5,11,0,7,2] [12] [] t169709 = true := by
  decide +kernel
def t169708 : CertTree := (.conflictDup 4 7 7 10)
theorem t169708_ok : checkTreeNode 12 85 13 [1,3,0,6,12,9,5,11,7,8,2] [] [] t169708 = true := by
  decide +kernel
def t169707 : CertTree := (.conflictDup 1 3 8 10)
theorem t169707_ok : checkTreeNode 12 85 13 [1,3,12,6,0,9,5,11,7,8,2] [] [] t169707 = true := by
  decide +kernel
def t169706 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169706_ok : checkTreeNode 12 85 13 [1,3,0,6,0,9,5,11,7,8,2] [12] [] t169706 = true := by
  decide +kernel
def t169705 : CertTree := (.conflictDup 3 6 7 10)
theorem t169705_ok : checkTreeNode 12 85 13 [1,3,0,6,8,12,5,10,7,9,2] [] [] t169705 = true := by
  decide +kernel
def t169704 : CertTree := (.conflictDup 2 4 8 11)
theorem t169704_ok : checkTreeNode 12 85 13 [1,3,12,6,8,0,5,10,7,9,2] [] [] t169704 = true := by
  decide +kernel
def t169703 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169703_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,5,10,7,9,2] [12] [] t169703 = true := by
  decide +kernel
def t169702 : CertTree := (.branch false t192999 [(2,t193000),(8,t193001)])
theorem t169702_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,5,7,0,8,2] [] [] t169702 = true := by
  dsimp only [t169702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192999_ok,t193000_ok,t193001_ok]
  decide +kernel
def t169701 : CertTree := (.branch false t192996 [(2,t192997),(5,t192998)])
theorem t169701_ok : checkTreeNode 12 85 13 [1,3,0,6,9,0,5,7,11,8,2] [] [] t169701 = true := by
  dsimp only [t169701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192996_ok,t192997_ok,t192998_ok]
  decide +kernel
def t169700 : CertTree := (.branch false t192993 [(2,t192994),(8,t192995)])
theorem t169700_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,5,7,0,8,2] [] [] t169700 = true := by
  dsimp only [t169700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192993_ok,t192994_ok,t192995_ok]
  decide +kernel
def t169699 : CertTree := (.branch false t192990 [(2,t192991),(5,t192992)])
theorem t169699_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,5,7,8,9,2] [] [] t169699 = true := by
  dsimp only [t169699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192990_ok,t192991_ok,t192992_ok]
  decide +kernel
def t169698 : CertTree := (.advance 5 7 t192989)
theorem t169698_ok : checkTreeNode 12 85 13 [1,3,0,6,10,8,5,7,0,9,2] [] [] t169698 = true := by
  dsimp only [t169698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192989_ok]
  decide +kernel
def t169697 : CertTree := (.branch false t192986 [(2,t192987),(5,t192988)])
theorem t169697_ok : checkTreeNode 12 85 13 [1,3,0,6,8,0,5,7,10,9,2] [] [] t169697 = true := by
  dsimp only [t169697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192986_ok,t192987_ok,t192988_ok]
  decide +kernel
def t169696 : CertTree := (.branch false t192983 [(2,t192984),(8,t192985)])
theorem t169696_ok : checkTreeNode 12 85 13 [1,3,0,6,8,10,5,7,0,9,2] [] [] t169696 = true := by
  dsimp only [t169696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192983_ok,t192984_ok,t192985_ok]
  decide +kernel
def t134556 : CertTree := (.branch false t169753 [(3,t169754),(5,t169755),(9,t169756)])
theorem t134556_ok : checkTreeNode 12 85 12 [1,3,7,0,6,0,5,9,8,0,2] [] [] t134556 = true := by
  dsimp only [t134556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169753_ok,t169754_ok,t169755_ok,t169756_ok]
  decide +kernel
def t134555 : CertTree := (.branch false t169749 [(3,t169750),(7,t169751),(9,t169752)])
theorem t134555_ok : checkTreeNode 12 85 12 [1,3,7,0,6,9,5,0,8,0,2] [] [] t134555 = true := by
  dsimp only [t134555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169749_ok,t169750_ok,t169751_ok,t169752_ok]
  decide +kernel
def t134554 : CertTree := (.branch false t169745 [(3,t169746),(5,t169747),(9,t169748)])
theorem t134554_ok : checkTreeNode 12 85 12 [1,3,7,0,6,0,5,8,9,0,2] [] [] t134554 = true := by
  dsimp only [t134554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169745_ok,t169746_ok,t169747_ok,t169748_ok]
  decide +kernel
def t134553 : CertTree := (.conflictDup 3 5 6 8)
theorem t134553_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,5,11,8,7,2] [] [] t134553 = true := by
  decide +kernel
def t134552 : CertTree := (.conflictDup 3 5 5 7)
theorem t134552_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,5,0,8,7,2] [] [] t134552 = true := by
  decide +kernel
def t134551 : CertTree := (.conflictDup 2 4 8 11)
theorem t134551_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,5,0,8,7,2] [] [] t134551 = true := by
  decide +kernel
def t134550 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134550_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,5,0,8,7,2] [11] [] t134550 = true := by
  decide +kernel
def t134549 : CertTree := (.branch false t169742 [(2,t169743),(4,t169744)])
theorem t134549_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,5,8,10,7,2] [] [] t134549 = true := by
  dsimp only [t134549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169742_ok,t169743_ok,t169744_ok]
  decide +kernel
def t134548 : CertTree := (.conflictDup 3 5 8 10)
theorem t134548_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,5,8,10,7,2] [] [] t134548 = true := by
  decide +kernel
def t134547 : CertTree := (.conflictDup 2 4 8 10)
theorem t134547_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,5,8,10,7,2] [] [] t134547 = true := by
  decide +kernel
def t134546 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134546_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,5,8,10,7,2] [11] [] t134546 = true := by
  decide +kernel
def t134545 : CertTree := (.branch false t169739 [(2,t169740),(4,t169741)])
theorem t134545_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,5,8,11,7,2] [] [] t134545 = true := by
  dsimp only [t134545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169739_ok,t169740_ok,t169741_ok]
  decide +kernel
def t134544 : CertTree := (.branch false t169736 [(2,t169737),(8,t169738)])
theorem t134544_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,5,8,0,7,2] [] [] t134544 = true := by
  dsimp only [t134544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169736_ok,t169737_ok,t169738_ok]
  decide +kernel
def t134543 : CertTree := (.conflictDup 0 3 5 7)
theorem t134543_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,5,8,0,7,2] [] [] t134543 = true := by
  decide +kernel
def t134542 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134542_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,5,8,0,7,2] [11] [] t134542 = true := by
  decide +kernel
def t134541 : CertTree := (.branch false t169733 [(2,t169734),(5,t169735)])
theorem t134541_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,5,8,11,7,2] [] [] t134541 = true := by
  dsimp only [t134541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169733_ok,t169734_ok,t169735_ok]
  decide +kernel
def t134540 : CertTree := (.conflictDup 3 5 5 7)
theorem t134540_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,5,8,0,7,2] [] [] t134540 = true := by
  decide +kernel
def t134539 : CertTree := (.branch false t169730 [(5,t169731),(8,t169732)])
theorem t134539_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,5,8,0,7,2] [] [] t134539 = true := by
  dsimp only [t134539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169730_ok,t169731_ok,t169732_ok]
  decide +kernel
def t134538 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134538_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,5,8,0,7,2] [11] [] t134538 = true := by
  decide +kernel
def t134537 : CertTree := (.branch false t169727 [(2,t169728),(4,t169729)])
theorem t134537_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,11,10,7,2] [] [] t134537 = true := by
  dsimp only [t134537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169727_ok,t169728_ok,t169729_ok]
  decide +kernel
def t134536 : CertTree := (.conflictDup 4 6 8 11)
theorem t134536_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,5,0,10,7,2] [] [] t134536 = true := by
  decide +kernel
def t134535 : CertTree := (.conflictDup 2 4 8 10)
theorem t134535_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,5,0,10,7,2] [] [] t134535 = true := by
  decide +kernel
def t134534 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134534_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,0,10,7,2] [11] [] t134534 = true := by
  decide +kernel
def t134533 : CertTree := (.branch false t169724 [(2,t169725),(4,t169726)])
theorem t134533_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,10,11,7,2] [] [] t134533 = true := by
  dsimp only [t134533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169724_ok,t169725_ok,t169726_ok]
  decide +kernel
def t134532 : CertTree := (.branch false t169721 [(2,t169722),(8,t169723)])
theorem t134532_ok : checkTreeNode 12 85 12 [1,3,0,6,11,8,5,10,0,7,2] [] [] t134532 = true := by
  dsimp only [t134532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169721_ok,t169722_ok,t169723_ok]
  decide +kernel
def t134531 : CertTree := (.conflictDup 0 3 6 8)
theorem t134531_ok : checkTreeNode 12 85 12 [1,3,11,6,0,8,5,10,0,7,2] [] [] t134531 = true := by
  decide +kernel
def t134530 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134530_ok : checkTreeNode 12 85 12 [1,3,0,6,0,8,5,10,0,7,2] [11] [] t134530 = true := by
  decide +kernel
def t134529 : CertTree := (.conflictDup 4 6 8 10)
theorem t134529_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,0,11,7,2] [] [] t134529 = true := by
  decide +kernel
def t134528 : CertTree := (.conflictDup 3 5 6 8)
theorem t134528_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,11,0,7,2] [] [] t134528 = true := by
  decide +kernel
def t134527 : CertTree := (.dual 3 [(1,p 0xba2420e)] [])
theorem t134527_ok : checkTreeNode 12 85 12 [1,3,11,6,10,8,5,0,0,7,2] [] [] t134527 = true := by
  decide +kernel
def t134526 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134526_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,0,0,7,2] [11] [] t134526 = true := by
  decide +kernel
def t134525 : CertTree := (.branch false t169718 [(2,t169719),(5,t169720)])
theorem t134525_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,5,11,10,7,2] [] [] t134525 = true := by
  dsimp only [t134525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169718_ok,t169719_ok,t169720_ok]
  decide +kernel
def t134524 : CertTree := (.conflictDup 4 6 8 11)
theorem t134524_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,5,0,10,7,2] [] [] t134524 = true := by
  decide +kernel
def t134523 : CertTree := (.conflictDup 2 4 8 10)
theorem t134523_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,5,0,10,7,2] [] [] t134523 = true := by
  decide +kernel
def t134522 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134522_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,5,0,10,7,2] [11] [] t134522 = true := by
  decide +kernel
def t134521 : CertTree := (.branch false t169715 [(2,t169716),(5,t169717)])
theorem t134521_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,5,10,11,7,2] [] [] t134521 = true := by
  dsimp only [t134521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169715_ok,t169716_ok,t169717_ok]
  decide +kernel
def t134520 : CertTree := (.branch false t169712 [(2,t169713),(8,t169714)])
theorem t134520_ok : checkTreeNode 12 85 12 [1,3,0,6,8,11,5,10,0,7,2] [] [] t134520 = true := by
  dsimp only [t134520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169712_ok,t169713_ok,t169714_ok]
  decide +kernel
def t134519 : CertTree := (.conflictDup 0 3 6 8)
theorem t134519_ok : checkTreeNode 12 85 12 [1,3,11,6,8,0,5,10,0,7,2] [] [] t134519 = true := by
  decide +kernel
def t134518 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134518_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,5,10,0,7,2] [11] [] t134518 = true := by
  decide +kernel
def t134517 : CertTree := (.conflictDup 4 6 8 10)
theorem t134517_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,0,11,7,2] [] [] t134517 = true := by
  decide +kernel
def t134516 : CertTree := (.branch false t169709 [(2,t169710),(8,t169711)])
theorem t134516_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,11,0,7,2] [] [] t134516 = true := by
  dsimp only [t134516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169709_ok,t169710_ok,t169711_ok]
  decide +kernel
def t134515 : CertTree := (.conflictDup 0 3 5 7)
theorem t134515_ok : checkTreeNode 12 85 12 [1,3,11,6,8,10,5,0,0,7,2] [] [] t134515 = true := by
  decide +kernel
def t134514 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134514_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,0,0,7,2] [11] [] t134514 = true := by
  decide +kernel
def t134513 : CertTree := (.conflictDup 5 7 7 9)
theorem t134513_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,5,9,7,8,2] [] [] t134513 = true := by
  decide +kernel
def t134512 : CertTree := (.conflictDup 3 5 8 11)
theorem t134512_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,5,9,7,8,2] [] [] t134512 = true := by
  decide +kernel
def t134511 : CertTree := (.conflictDup 2 4 8 11)
theorem t134511_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,5,9,7,8,2] [] [] t134511 = true := by
  decide +kernel
def t134510 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134510_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,5,9,7,8,2] [11] [] t134510 = true := by
  decide +kernel
def t134509 : CertTree := (.branch false t169706 [(2,t169707),(4,t169708)])
theorem t134509_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,5,11,7,8,2] [] [] t134509 = true := by
  dsimp only [t134509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169706_ok,t169707_ok,t169708_ok]
  decide +kernel
def t134508 : CertTree := (.conflictDup 3 5 8 11)
theorem t134508_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,5,0,7,8,2] [] [] t134508 = true := by
  decide +kernel
def t134507 : CertTree := (.conflictDup 2 4 8 11)
theorem t134507_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,5,0,7,8,2] [] [] t134507 = true := by
  decide +kernel
def t134506 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134506_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,5,0,7,8,2] [11] [] t134506 = true := by
  decide +kernel
def t134505 : CertTree := (.branch false t169703 [(2,t169704),(5,t169705)])
theorem t134505_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,5,10,7,9,2] [] [] t134505 = true := by
  dsimp only [t134505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169703_ok,t169704_ok,t169705_ok]
  decide +kernel
def t134504 : CertTree := (.conflictDup 5 7 7 9)
theorem t134504_ok : checkTreeNode 12 85 12 [1,3,0,6,0,11,5,7,9,8,2] [] [] t134504 = true := by
  decide +kernel
def t134503 : CertTree := (.conflictDup 3 5 8 10)
theorem t134503_ok : checkTreeNode 12 85 12 [1,3,0,6,11,0,5,7,9,8,2] [] [] t134503 = true := by
  decide +kernel
def t134502 : CertTree := (.conflictDup 2 4 8 10)
theorem t134502_ok : checkTreeNode 12 85 12 [1,3,11,6,0,0,5,7,9,8,2] [] [] t134502 = true := by
  decide +kernel
def t134501 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t134501_ok : checkTreeNode 12 85 12 [1,3,0,6,0,0,5,7,9,8,2] [11] [] t134501 = true := by
  decide +kernel
def t134500 : CertTree := (.conflictDup 5 8 8 11)
theorem t134500_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,5,7,11,8,2] [] [] t134500 = true := by
  decide +kernel
def t134499 : CertTree := (.advance 6 8 t169702)
theorem t134499_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,5,7,0,8,2] [] [] t134499 = true := by
  dsimp only [t134499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169702_ok]
  decide +kernel
def t134498 : CertTree := (.conflictDup 0 4 5 8)
theorem t134498_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,5,7,0,8,2] [] [] t134498 = true := by
  decide +kernel
def t134497 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134497_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,5,7,0,8,2] [11] [] t134497 = true := by
  decide +kernel
def t134496 : CertTree := (.advance 6 8 t169701)
theorem t134496_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,5,7,11,8,2] [] [] t134496 = true := by
  dsimp only [t134496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169701_ok]
  decide +kernel
def t134495 : CertTree := (.advance 6 8 t169700)
theorem t134495_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,5,7,0,8,2] [] [] t134495 = true := by
  dsimp only [t134495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169700_ok]
  decide +kernel
def t134494 : CertTree := (.conflictDup 0 3 3 5)
theorem t134494_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,5,7,0,8,2] [] [] t134494 = true := by
  decide +kernel
def t134493 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134493_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,5,7,0,8,2] [11] [] t134493 = true := by
  decide +kernel
def t134492 : CertTree := (.advance 6 8 t169699)
theorem t134492_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,5,7,8,9,2] [] [] t134492 = true := by
  dsimp only [t134492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169699_ok]
  decide +kernel
def t134491 : CertTree := (.advance 6 8 t169698)
theorem t134491_ok : checkTreeNode 12 85 12 [1,3,0,6,10,8,5,7,0,9,2] [] [] t134491 = true := by
  dsimp only [t134491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169698_ok]
  decide +kernel
def t134490 : CertTree := (.advance 6 8 t169697)
theorem t134490_ok : checkTreeNode 12 85 12 [1,3,0,6,8,0,5,7,10,9,2] [] [] t134490 = true := by
  dsimp only [t134490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169697_ok]
  decide +kernel
def t134489 : CertTree := (.advance 6 8 t169696)
theorem t134489_ok : checkTreeNode 12 85 12 [1,3,0,6,8,10,5,7,0,9,2] [] [] t134489 = true := by
  dsimp only [t134489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169696_ok]
  decide +kernel
def t96281 : CertTree := (.advance 0 3 t134556)
theorem t96281_ok : checkTreeNode 12 85 11 [1,3,7,0,6,0,5,9,8,0,2] [] [] t96281 = true := by
  dsimp only [t96281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134556_ok]
  decide +kernel
def t96280 : CertTree := (.advance 0 3 t134555)
theorem t96280_ok : checkTreeNode 12 85 11 [1,3,7,0,6,9,5,0,8,0,2] [] [] t96280 = true := by
  dsimp only [t96280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134555_ok]
  decide +kernel
def t96279 : CertTree := (.advance 0 3 t134554)
theorem t96279_ok : checkTreeNode 12 85 11 [1,3,7,0,6,0,5,8,9,0,2] [] [] t96279 = true := by
  dsimp only [t96279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134554_ok]
  decide +kernel
def t96278 : CertTree := (.conflictDup 6 8 8 10)
theorem t96278_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,10,8,7,2] [] [] t96278 = true := by
  decide +kernel
def t96277 : CertTree := (.conflictDup 5 7 8 10)
theorem t96277_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,5,0,8,7,2] [] [] t96277 = true := by
  decide +kernel
def t96276 : CertTree := (.branch false t134550 [(2,t134551),(5,t134552),(7,t134553)])
theorem t96276_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,5,0,8,7,2] [] [] t96276 = true := by
  dsimp only [t96276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134550_ok,t134551_ok,t134552_ok,t134553_ok]
  decide +kernel
def t96275 : CertTree := (.dual 2 [(1,p 0x44841c7962948)] [])
theorem t96275_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,5,0,8,7,2] [] [] t96275 = true := by
  decide +kernel
def t96274 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t96274_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,0,8,7,2] [10] [] t96274 = true := by
  decide +kernel
def t96273 : CertTree := (.branch false t134546 [(2,t134547),(4,t134548),(5,t134549)])
theorem t96273_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,8,10,7,2] [] [] t96273 = true := by
  dsimp only [t96273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134546_ok,t134547_ok,t134548_ok,t134549_ok]
  decide +kernel
def t96272 : CertTree := (.branch false t134542 [(2,t134543),(4,t134544),(8,t134545)])
theorem t96272_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,5,8,0,7,2] [] [] t96272 = true := by
  dsimp only [t96272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134542_ok,t134543_ok,t134544_ok,t134545_ok]
  decide +kernel
def t96271 : CertTree := (.branch false t134538 [(2,t134539),(5,t134540),(8,t134541)])
theorem t96271_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,5,8,0,7,2] [] [] t96271 = true := by
  dsimp only [t96271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134538_ok,t134539_ok,t134540_ok,t134541_ok]
  decide +kernel
def t96270 : CertTree := (.conflictDup 1 3 6 8)
theorem t96270_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,5,8,0,7,2] [] [] t96270 = true := by
  decide +kernel
def t96269 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96269_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,8,0,7,2] [10] [] t96269 = true := by
  decide +kernel
def t96268 : CertTree := (.branch false t134534 [(2,t134535),(4,t134536),(7,t134537)])
theorem t96268_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,0,10,7,2] [] [] t96268 = true := by
  dsimp only [t96268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134534_ok,t134535_ok,t134536_ok,t134537_ok]
  decide +kernel
def t96267 : CertTree := (.branch false t134530 [(2,t134531),(4,t134532),(8,t134533)])
theorem t96267_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,10,0,7,2] [] [] t96267 = true := by
  dsimp only [t96267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134530_ok,t134531_ok,t134532_ok,t134533_ok]
  decide +kernel
def t96266 : CertTree := (.branch false t134526 [(2,t134527),(7,t134528),(8,t134529)])
theorem t96266_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,5,0,0,7,2] [] [] t96266 = true := by
  dsimp only [t96266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134526_ok,t134527_ok,t134528_ok,t134529_ok]
  decide +kernel
def t96265 : CertTree := (.conflictDup 1 3 5 7)
theorem t96265_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,5,0,0,7,2] [] [] t96265 = true := by
  decide +kernel
def t96264 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96264_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,0,0,7,2] [10] [] t96264 = true := by
  decide +kernel
def t96263 : CertTree := (.branch false t134522 [(2,t134523),(5,t134524),(7,t134525)])
theorem t96263_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,0,10,7,2] [] [] t96263 = true := by
  dsimp only [t96263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134522_ok,t134523_ok,t134524_ok,t134525_ok]
  decide +kernel
def t96262 : CertTree := (.branch false t134518 [(2,t134519),(5,t134520),(8,t134521)])
theorem t96262_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,10,0,7,2] [] [] t96262 = true := by
  dsimp only [t96262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134518_ok,t134519_ok,t134520_ok,t134521_ok]
  decide +kernel
def t96261 : CertTree := (.branch false t134514 [(2,t134515),(7,t134516),(8,t134517)])
theorem t96261_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,5,0,0,7,2] [] [] t96261 = true := by
  dsimp only [t96261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134514_ok,t134515_ok,t134516_ok,t134517_ok]
  decide +kernel
def t96260 : CertTree := (.conflictDup 0 3 3 5)
theorem t96260_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,5,0,0,7,2] [] [] t96260 = true := by
  decide +kernel
def t96259 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96259_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,0,0,7,2] [10] [] t96259 = true := by
  decide +kernel
def t96258 : CertTree := (.branch false t134510 [(2,t134511),(4,t134512),(5,t134513)])
theorem t96258_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,9,7,8,2] [] [] t96258 = true := by
  dsimp only [t96258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134510_ok,t134511_ok,t134512_ok,t134513_ok]
  decide +kernel
def t96257 : CertTree := (.branch false t134506 [(2,t134507),(4,t134508),(7,t134509)])
theorem t96257_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,5,0,7,8,2] [] [] t96257 = true := by
  dsimp only [t96257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134506_ok,t134507_ok,t134508_ok,t134509_ok]
  decide +kernel
def t96256 : CertTree := (.conflictDup 5 7 7 9)
theorem t96256_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,5,8,7,9,2] [] [] t96256 = true := by
  decide +kernel
def t96255 : CertTree := (.conflictDup 3 5 8 10)
theorem t96255_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,5,8,7,9,2] [] [] t96255 = true := by
  decide +kernel
def t96254 : CertTree := (.conflictDup 2 4 8 10)
theorem t96254_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,5,8,7,9,2] [] [] t96254 = true := by
  decide +kernel
def t96253 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96253_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,8,7,9,2] [10] [] t96253 = true := by
  decide +kernel
def t96252 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96252_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,5,8,7,10,2] [] [] t96252 = true := by
  decide +kernel
def t96251 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96251_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,5,8,7,0,2] [] [] t96251 = true := by
  decide +kernel
def t96250 : CertTree := (.conflictDup 0 4 6 9)
theorem t96250_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,5,8,7,0,2] [] [] t96250 = true := by
  decide +kernel
def t96249 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96249_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,5,8,7,0,2] [10] [] t96249 = true := by
  decide +kernel
def t96248 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96248_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,10,7,9,2] [] [] t96248 = true := by
  decide +kernel
def t96247 : CertTree := (.conflictDup 4 6 8 11)
theorem t96247_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,5,0,7,9,2] [] [] t96247 = true := by
  decide +kernel
def t96246 : CertTree := (.conflictDup 2 4 8 10)
theorem t96246_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,5,0,7,9,2] [] [] t96246 = true := by
  decide +kernel
def t96245 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96245_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,0,7,9,2] [10] [] t96245 = true := by
  decide +kernel
def t96244 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96244_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,9,7,10,2] [] [] t96244 = true := by
  decide +kernel
def t96243 : CertTree := (.conflictDup 3 5 7 9)
theorem t96243_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,5,9,7,0,2] [] [] t96243 = true := by
  decide +kernel
def t96242 : CertTree := (.conflictDup 2 4 7 9)
theorem t96242_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,5,9,7,0,2] [] [] t96242 = true := by
  decide +kernel
def t96241 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96241_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,9,7,0,2] [10] [] t96241 = true := by
  decide +kernel
def t96240 : CertTree := (.conflictDup 4 6 8 10)
theorem t96240_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,5,0,7,10,2] [] [] t96240 = true := by
  decide +kernel
def t96239 : CertTree := (.conflictDup 4 6 7 9)
theorem t96239_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,5,10,7,0,2] [] [] t96239 = true := by
  decide +kernel
def t96238 : CertTree := (.conflictDup 1 3 5 7)
theorem t96238_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,5,0,7,0,2] [] [] t96238 = true := by
  decide +kernel
def t96237 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96237_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,5,0,7,0,2] [10] [] t96237 = true := by
  decide +kernel
def t96236 : CertTree := (.advance 9 11 t134505)
theorem t96236_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,10,7,9,2] [] [] t96236 = true := by
  dsimp only [t96236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134505_ok]
  decide +kernel
def t96235 : CertTree := (.conflictDup 4 6 8 11)
theorem t96235_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,5,0,7,9,2] [] [] t96235 = true := by
  decide +kernel
def t96234 : CertTree := (.conflictDup 2 4 8 10)
theorem t96234_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,5,0,7,9,2] [] [] t96234 = true := by
  decide +kernel
def t96233 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96233_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,0,7,9,2] [10] [] t96233 = true := by
  decide +kernel
def t96232 : CertTree := (.branch false t134501 [(2,t134502),(4,t134503),(5,t134504)])
theorem t96232_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,7,9,8,2] [] [] t96232 = true := by
  dsimp only [t96232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134501_ok,t134502_ok,t134503_ok,t134504_ok]
  decide +kernel
def t96231 : CertTree := (.branch false t134497 [(2,t134498),(4,t134499),(8,t134500)])
theorem t96231_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,5,7,0,8,2] [] [] t96231 = true := by
  dsimp only [t96231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134497_ok,t134498_ok,t134499_ok,t134500_ok]
  decide +kernel
def t96230 : CertTree := (.branch false t134493 [(2,t134494),(5,t134495),(8,t134496)])
theorem t96230_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,5,7,0,8,2] [] [] t96230 = true := by
  dsimp only [t96230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134493_ok,t134494_ok,t134495_ok,t134496_ok]
  decide +kernel
def t96229 : CertTree := (.conflictDup 5 7 7 9)
theorem t96229_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,5,7,8,9,2] [] [] t96229 = true := by
  decide +kernel
def t96228 : CertTree := (.advance 9 11 t134492)
theorem t96228_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,5,7,8,9,2] [] [] t96228 = true := by
  dsimp only [t96228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134492_ok]
  decide +kernel
def t96227 : CertTree := (.conflictDup 1 4 8 11)
theorem t96227_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,5,7,8,9,2] [] [] t96227 = true := by
  decide +kernel
def t96226 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96226_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,5,7,8,9,2] [10] [] t96226 = true := by
  decide +kernel
def t96225 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t96225_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,7,10,9,2] [] [] t96225 = true := by
  decide +kernel
def t96224 : CertTree := (.advance 9 11 t134491)
theorem t96224_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,5,7,0,9,2] [] [] t96224 = true := by
  dsimp only [t96224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134491_ok]
  decide +kernel
def t96223 : CertTree := (.conflictDup 0 4 5 8)
theorem t96223_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,5,7,0,9,2] [] [] t96223 = true := by
  decide +kernel
def t96222 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t96222_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,7,0,9,2] [10] [] t96222 = true := by
  decide +kernel
def t96221 : CertTree := (.conflictDup 6 8 9 11)
theorem t96221_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,7,9,10,2] [] [] t96221 = true := by
  decide +kernel
def t96220 : CertTree := (.conflictDup 3 5 7 9)
theorem t96220_ok : checkTreeNode 12 85 11 [1,3,0,6,10,8,5,7,9,0,2] [] [] t96220 = true := by
  decide +kernel
def t96219 : CertTree := (.conflictDup 2 4 7 9)
theorem t96219_ok : checkTreeNode 12 85 11 [1,3,10,6,0,8,5,7,9,0,2] [] [] t96219 = true := by
  decide +kernel
def t96218 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96218_ok : checkTreeNode 12 85 11 [1,3,0,6,0,8,5,7,9,0,2] [10] [] t96218 = true := by
  decide +kernel
def t96217 : CertTree := (.conflictDup 6 8 9 11)
theorem t96217_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,5,7,0,10,2] [] [] t96217 = true := by
  decide +kernel
def t96216 : CertTree := (.conflictDup 4 6 7 9)
theorem t96216_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,5,7,10,0,2] [] [] t96216 = true := by
  decide +kernel
def t96215 : CertTree := (.conflictDup 0 4 5 8)
theorem t96215_ok : checkTreeNode 12 85 11 [1,3,10,6,9,8,5,7,0,0,2] [] [] t96215 = true := by
  decide +kernel
def t96214 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96214_ok : checkTreeNode 12 85 11 [1,3,0,6,9,8,5,7,0,0,2] [10] [] t96214 = true := by
  decide +kernel
def t96213 : CertTree := (.advance 9 11 t134490)
theorem t96213_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,7,10,9,2] [] [] t96213 = true := by
  dsimp only [t96213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134490_ok]
  decide +kernel
def t96212 : CertTree := (.advance 9 11 t134489)
theorem t96212_ok : checkTreeNode 12 85 11 [1,3,0,6,8,10,5,7,0,9,2] [] [] t96212 = true := by
  dsimp only [t96212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134489_ok]
  decide +kernel
def t96211 : CertTree := (.conflictDup 0 3 3 5)
theorem t96211_ok : checkTreeNode 12 85 11 [1,3,10,6,8,0,5,7,0,9,2] [] [] t96211 = true := by
  decide +kernel
def t96210 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t96210_ok : checkTreeNode 12 85 11 [1,3,0,6,8,0,5,7,0,9,2] [10] [] t96210 = true := by
  decide +kernel
def t58854 : CertTree := (.conflictDup 0 3 9 11)
theorem t58854_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,5,0,8,9,2] [] [] t58854 = true := by
  decide +kernel
def t58853 : CertTree := (.advance 1 3 t96281)
theorem t58853_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,5,9,8,0,2] [] [] t58853 = true := by
  dsimp only [t58853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96281_ok]
  decide +kernel
def t58852 : CertTree := (.advance 1 3 t96280)
theorem t58852_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,5,0,8,0,2] [] [] t58852 = true := by
  dsimp only [t58852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96280_ok]
  decide +kernel
def t58851 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t58851_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,5,0,8,0,2] [] [] t58851 = true := by
  decide +kernel
def t58850 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t58850_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,5,0,8,0,2] [9] [] t58850 = true := by
  decide +kernel
def t58849 : CertTree := (.conflictDup 0 3 9 11)
theorem t58849_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,5,8,0,9,2] [] [] t58849 = true := by
  decide +kernel
def t58848 : CertTree := (.advance 1 3 t96279)
theorem t58848_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,5,8,9,0,2] [] [] t58848 = true := by
  dsimp only [t58848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96279_ok]
  decide +kernel
def t58847 : CertTree := (.dual 10006 [(455,p 0xbae5a502d2712930949488e41862083102),(1818,p 0x174c94a02108),(1363,p 0x5c94a42108)] [])
theorem t58847_ok : checkTreeNode 12 85 10 [1,3,7,0,6,9,5,8,0,0,2] [] [] t58847 = true := by
  decide +kernel
def t58846 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c99062873103186),(1,p 0x175cb4a04a4e4473143188),(2,p 0xbae5a504473143188),(3,p 0x172d291e318a),(1,p 0xb528318c)] [])
theorem t58846_ok : checkTreeNode 12 85 10 [1,3,7,9,6,0,5,8,0,0,2] [] [] t58846 = true := by
  decide +kernel
def t58845 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c831478c41852082902),(1,p 0x175cb4a04a4e44731468a41842082102),(2,p 0xbae5a5044731468841842082102),(3,p 0x2e5a523c63142908),(1,p 0x16a5063182108)] [])
theorem t58845_ok : checkTreeNode 12 85 10 [1,3,7,0,6,0,5,8,0,0,2] [9] [] t58845 = true := by
  decide +kernel
def t58844 : CertTree := (.branch false t96274 [(2,t96275),(4,t96276),(5,t96277),(7,t96278)])
theorem t58844_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,0,8,7,2] [] [] t58844 = true := by
  dsimp only [t58844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96274_ok,t96275_ok,t96276_ok,t96277_ok,t96278_ok]
  decide +kernel
def t58843 : CertTree := (.branch false t96269 [(2,t96270),(4,t96271),(5,t96272),(8,t96273)])
theorem t58843_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,8,0,7,2] [] [] t58843 = true := by
  dsimp only [t58843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96269_ok,t96270_ok,t96271_ok,t96272_ok,t96273_ok]
  decide +kernel
def t58842 : CertTree := (.branch false t96264 [(2,t96265),(4,t96266),(7,t96267),(8,t96268)])
theorem t58842_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,0,0,7,2] [] [] t58842 = true := by
  dsimp only [t58842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96264_ok,t96265_ok,t96266_ok,t96267_ok,t96268_ok]
  decide +kernel
def t58841 : CertTree := (.branch false t96259 [(2,t96260),(5,t96261),(7,t96262),(8,t96263)])
theorem t58841_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,0,0,7,2] [] [] t58841 = true := by
  dsimp only [t58841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96259_ok,t96260_ok,t96261_ok,t96262_ok,t96263_ok]
  decide +kernel
def t58840 : CertTree := (.advance 9 11 t96258)
theorem t58840_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,9,7,8,2] [] [] t58840 = true := by
  dsimp only [t58840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96258_ok]
  decide +kernel
def t58839 : CertTree := (.advance 9 11 t96257)
theorem t58839_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,5,0,7,8,2] [] [] t58839 = true := by
  dsimp only [t58839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96257_ok]
  decide +kernel
def t58838 : CertTree := (.conflictDup 3 5 8 10)
theorem t58838_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,5,0,7,8,2] [] [] t58838 = true := by
  decide +kernel
def t58837 : CertTree := (.conflictDup 2 4 8 10)
theorem t58837_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,5,0,7,8,2] [] [] t58837 = true := by
  decide +kernel
def t58836 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t58836_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,0,7,8,2] [9] [] t58836 = true := by
  decide +kernel
def t58835 : CertTree := (.branch false t96253 [(2,t96254),(4,t96255),(5,t96256)])
theorem t58835_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,8,7,9,2] [] [] t58835 = true := by
  dsimp only [t58835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96253_ok,t96254_ok,t96255_ok,t96256_ok]
  decide +kernel
def t58834 : CertTree := (.branch false t96249 [(2,t96250),(4,t96251),(9,t96252)])
theorem t58834_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,5,8,7,0,2] [] [] t58834 = true := by
  dsimp only [t58834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96249_ok,t96250_ok,t96251_ok,t96252_ok]
  decide +kernel
def t58833 : CertTree := (.conflictDup 3 5 7 9)
theorem t58833_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,5,8,7,0,2] [] [] t58833 = true := by
  decide +kernel
def t58832 : CertTree := (.conflictDup 2 4 7 9)
theorem t58832_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,5,8,7,0,2] [] [] t58832 = true := by
  decide +kernel
def t58831 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t58831_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,8,7,0,2] [9] [] t58831 = true := by
  decide +kernel
def t58830 : CertTree := (.branch false t96245 [(2,t96246),(4,t96247),(7,t96248)])
theorem t58830_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,0,7,9,2] [] [] t58830 = true := by
  dsimp only [t58830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96245_ok,t96246_ok,t96247_ok,t96248_ok]
  decide +kernel
def t58829 : CertTree := (.branch false t96241 [(2,t96242),(4,t96243),(9,t96244)])
theorem t58829_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,9,7,0,2] [] [] t58829 = true := by
  dsimp only [t58829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96241_ok,t96242_ok,t96243_ok,t96244_ok]
  decide +kernel
def t58828 : CertTree := (.branch false t96237 [(2,t96238),(7,t96239),(9,t96240)])
theorem t58828_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,5,0,7,0,2] [] [] t58828 = true := by
  dsimp only [t58828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96237_ok,t96238_ok,t96239_ok,t96240_ok]
  decide +kernel
def t58827 : CertTree := (.conflictDup 0 3 5 7)
theorem t58827_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,5,0,7,0,2] [] [] t58827 = true := by
  decide +kernel
def t58826 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58826_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,0,7,0,2] [9] [] t58826 = true := by
  decide +kernel
def t58825 : CertTree := (.branch false t96233 [(2,t96234),(5,t96235),(7,t96236)])
theorem t58825_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,0,7,9,2] [] [] t58825 = true := by
  dsimp only [t58825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96233_ok,t96234_ok,t96235_ok,t96236_ok]
  decide +kernel
def t58824 : CertTree := (.conflictDup 3 5 6 8)
theorem t58824_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,9,7,0,2] [] [] t58824 = true := by
  decide +kernel
def t58823 : CertTree := (.conflictDup 3 5 5 7)
theorem t58823_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,5,0,7,0,2] [] [] t58823 = true := by
  decide +kernel
def t58822 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t58822_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,5,0,7,0,2] [] [] t58822 = true := by
  decide +kernel
def t58821 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58821_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,0,7,0,2] [9] [] t58821 = true := by
  decide +kernel
def t58820 : CertTree := (.advance 9 11 t96232)
theorem t58820_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,7,9,8,2] [] [] t58820 = true := by
  dsimp only [t58820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96232_ok]
  decide +kernel
def t58819 : CertTree := (.advance 9 11 t96231)
theorem t58819_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,5,7,0,8,2] [] [] t58819 = true := by
  dsimp only [t58819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96231_ok]
  decide +kernel
def t58818 : CertTree := (.advance 9 11 t96230)
theorem t58818_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,5,7,0,8,2] [] [] t58818 = true := by
  dsimp only [t58818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96230_ok]
  decide +kernel
def t58817 : CertTree := (.conflictDup 1 3 6 8)
theorem t58817_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,5,7,0,8,2] [] [] t58817 = true := by
  decide +kernel
def t58816 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t58816_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,7,0,8,2] [9] [] t58816 = true := by
  decide +kernel
def t58815 : CertTree := (.branch false t96226 [(2,t96227),(4,t96228),(5,t96229)])
theorem t58815_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,7,8,9,2] [] [] t58815 = true := by
  dsimp only [t58815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96226_ok,t96227_ok,t96228_ok,t96229_ok]
  decide +kernel
def t58814 : CertTree := (.dual 10002 [(476,p 0x5cb5245a902d472239482c518828c2),(238,p 0x5cb5245a902d4722394824418820c2),(715,p 0x2e5a922d481e314824418820c2)] [])
theorem t58814_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,5,7,8,0,2] [] [] t58814 = true := by
  decide +kernel
def t58813 : CertTree := (.conflictDup 3 5 7 9)
theorem t58813_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,5,7,8,0,2] [] [] t58813 = true := by
  decide +kernel
def t58812 : CertTree := (.conflictDup 2 4 7 9)
theorem t58812_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,5,7,8,0,2] [] [] t58812 = true := by
  decide +kernel
def t58811 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t58811_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,5,7,8,0,2] [9] [] t58811 = true := by
  decide +kernel
def t58810 : CertTree := (.branch false t96222 [(2,t96223),(4,t96224),(8,t96225)])
theorem t58810_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,7,0,9,2] [] [] t58810 = true := by
  dsimp only [t58810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96222_ok,t96223_ok,t96224_ok,t96225_ok]
  decide +kernel
def t58809 : CertTree := (.branch false t96218 [(2,t96219),(4,t96220),(9,t96221)])
theorem t58809_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,7,9,0,2] [] [] t58809 = true := by
  dsimp only [t58809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96218_ok,t96219_ok,t96220_ok,t96221_ok]
  decide +kernel
def t58808 : CertTree := (.branch false t96214 [(2,t96215),(8,t96216),(9,t96217)])
theorem t58808_ok : checkTreeNode 12 85 10 [1,3,0,6,9,8,5,7,0,0,2] [] [] t58808 = true := by
  dsimp only [t58808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96214_ok,t96215_ok,t96216_ok,t96217_ok]
  decide +kernel
def t58807 : CertTree := (.conflictDup 1 3 6 8)
theorem t58807_ok : checkTreeNode 12 85 10 [1,3,9,6,0,8,5,7,0,0,2] [] [] t58807 = true := by
  decide +kernel
def t58806 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58806_ok : checkTreeNode 12 85 10 [1,3,0,6,0,8,5,7,0,0,2] [9] [] t58806 = true := by
  decide +kernel
def t58805 : CertTree := (.branch false t96210 [(2,t96211),(5,t96212),(8,t96213)])
theorem t58805_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,7,0,9,2] [] [] t58805 = true := by
  dsimp only [t58805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96210_ok,t96211_ok,t96212_ok,t96213_ok]
  decide +kernel
def t58804 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t58804_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,7,9,0,2] [] [] t58804 = true := by
  decide +kernel
def t58803 : CertTree := (.conflictDup 3 5 5 7)
theorem t58803_ok : checkTreeNode 12 85 10 [1,3,0,6,8,9,5,7,0,0,2] [] [] t58803 = true := by
  decide +kernel
def t58802 : CertTree := (.conflictDup 1 3 6 8)
theorem t58802_ok : checkTreeNode 12 85 10 [1,3,9,6,8,0,5,7,0,0,2] [] [] t58802 = true := by
  decide +kernel
def t58801 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t58801_ok : checkTreeNode 12 85 10 [1,3,0,6,8,0,5,7,0,0,2] [9] [] t58801 = true := by
  decide +kernel
def t31219 : CertTree := (.conflictDup 1 3 9 11)
theorem t31219_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,5,0,0,8,2] [] [] t31219 = true := by
  decide +kernel
def t31218 : CertTree := (.branch false t58850 [(3,t58851),(5,t58852),(7,t58853),(9,t58854)])
theorem t31218_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,5,0,8,0,2] [] [] t31218 = true := by
  dsimp only [t31218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58850_ok,t58851_ok,t58852_ok,t58853_ok,t58854_ok]
  decide +kernel
def t31217 : CertTree := (.branch false t58845 [(3,t58846),(5,t58847),(8,t58848),(9,t58849)])
theorem t31217_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,5,8,0,0,2] [] [] t31217 = true := by
  dsimp only [t31217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58845_ok,t58846_ok,t58847_ok,t58848_ok,t58849_ok]
  decide +kernel
def t31216 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(1538,p 0x5d344841c2108),(1923,p 0x174c84202108)] [])
theorem t31216_ok : checkTreeNode 12 85 9 [1,3,7,0,6,8,5,0,0,0,2] [] [] t31216 = true := by
  decide +kernel
def t31215 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t31215_ok : checkTreeNode 12 85 9 [1,3,7,8,6,0,5,0,0,0,2] [] [] t31215 = true := by
  decide +kernel
def t31214 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t31214_ok : checkTreeNode 12 85 9 [1,3,7,0,6,0,5,0,0,0,2] [8] [] t31214 = true := by
  decide +kernel
def t31213 : CertTree := (.advance 9 11 t58844)
theorem t31213_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,0,8,7,2] [] [] t31213 = true := by
  dsimp only [t31213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58844_ok]
  decide +kernel
def t31212 : CertTree := (.advance 9 11 t58843)
theorem t31212_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,8,0,7,2] [] [] t31212 = true := by
  dsimp only [t31212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58843_ok]
  decide +kernel
def t31211 : CertTree := (.advance 9 11 t58842)
theorem t31211_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,5,0,0,7,2] [] [] t31211 = true := by
  dsimp only [t31211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58842_ok]
  decide +kernel
def t31210 : CertTree := (.advance 9 11 t58841)
theorem t31210_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,5,0,0,7,2] [] [] t31210 = true := by
  dsimp only [t31210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58841_ok]
  decide +kernel
def t31209 : CertTree := (.dual 10001 [(1667,p 0x1744841c79a2948),(1666,p 0x1744841c7962948),(834,p 0x1121071e294a),(833,p 0x44841c294a)] [])
theorem t31209_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,5,0,0,7,2] [] [] t31209 = true := by
  decide +kernel
def t31208 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t31208_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,0,0,7,2] [8] [] t31208 = true := by
  decide +kernel
def t31207 : CertTree := (.branch false t58836 [(2,t58837),(4,t58838),(5,t58839),(7,t58840)])
theorem t31207_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,0,7,8,2] [] [] t31207 = true := by
  dsimp only [t31207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58836_ok,t58837_ok,t58838_ok,t58839_ok,t58840_ok]
  decide +kernel
def t31206 : CertTree := (.branch false t58831 [(2,t58832),(4,t58833),(5,t58834),(9,t58835)])
theorem t31206_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,8,7,0,2] [] [] t31206 = true := by
  dsimp only [t31206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58831_ok,t58832_ok,t58833_ok,t58834_ok,t58835_ok]
  decide +kernel
def t31205 : CertTree := (.branch false t58826 [(2,t58827),(4,t58828),(7,t58829),(9,t58830)])
theorem t31205_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,5,0,7,0,2] [] [] t31205 = true := by
  dsimp only [t31205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58826_ok,t58827_ok,t58828_ok,t58829_ok,t58830_ok]
  decide +kernel
def t31204 : CertTree := (.branch false t58821 [(2,t58822),(5,t58823),(7,t58824),(9,t58825)])
theorem t31204_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,5,0,7,0,2] [] [] t31204 = true := by
  dsimp only [t31204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58821_ok,t58822_ok,t58823_ok,t58824_ok,t58825_ok]
  decide +kernel
def t31203 : CertTree := (.dual 10000 [(294,p 0x172d49264a0e44f18a40a51852882942),(1177,p 0x2e5a924c841c79a2948),(882,p 0x5a944c841c7962948),(1176,p 0x5a9444841c7962948)] [])
theorem t31203_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,5,0,7,0,2] [] [] t31203 = true := by
  decide +kernel
def t31202 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t31202_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,0,7,0,2] [8] [] t31202 = true := by
  decide +kernel
def t31201 : CertTree := (.branch false t58816 [(2,t58817),(4,t58818),(5,t58819),(8,t58820)])
theorem t31201_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,7,0,8,2] [] [] t31201 = true := by
  dsimp only [t31201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58816_ok,t58817_ok,t58818_ok,t58819_ok,t58820_ok]
  decide +kernel
def t31200 : CertTree := (.branch false t58811 [(2,t58812),(4,t58813),(5,t58814),(9,t58815)])
theorem t31200_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,7,8,0,2] [] [] t31200 = true := by
  dsimp only [t31200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58811_ok,t58812_ok,t58813_ok,t58814_ok,t58815_ok]
  decide +kernel
def t31199 : CertTree := (.branch false t58806 [(2,t58807),(4,t58808),(8,t58809),(9,t58810)])
theorem t31199_ok : checkTreeNode 12 85 9 [1,3,0,6,0,8,5,7,0,0,2] [] [] t31199 = true := by
  dsimp only [t31199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58806_ok,t58807_ok,t58808_ok,t58809_ok,t58810_ok]
  decide +kernel
def t31198 : CertTree := (.branch false t58801 [(2,t58802),(5,t58803),(8,t58804),(9,t58805)])
theorem t31198_ok : checkTreeNode 12 85 9 [1,3,0,6,8,0,5,7,0,0,2] [] [] t31198 = true := by
  dsimp only [t31198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58801_ok,t58802_ok,t58803_ok,t58804_ok,t58805_ok]
  decide +kernel
def t31197 : CertTree := (.conflictDup 0 3 6 8)
theorem t31197_ok : checkTreeNode 12 85 9 [1,3,8,6,0,0,5,7,0,0,2] [] [] t31197 = true := by
  decide +kernel
def t31196 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t31196_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,5,7,0,0,2] [8] [] t31196 = true := by
  decide +kernel
def t15590 : CertTree := (.branch false t31214 [(3,t31215),(5,t31216),(7,t31217),(8,t31218),(9,t31219)])
theorem t15590_ok : checkTreeNode 12 85 8 [1,3,7,0,6,0,5,0,0,0,2] [] [] t15590 = true := by
  dsimp only [t15590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31214_ok,t31215_ok,t31216_ok,t31217_ok,t31218_ok,t31219_ok]
  decide +kernel
def t15589 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t15589_ok : checkTreeNode 12 85 8 [1,3,0,0,6,0,5,0,0,0,2] [7] [] t15589 = true := by
  decide +kernel
def t15588 : CertTree := (.branch false t31208 [(2,t31209),(4,t31210),(5,t31211),(7,t31212),(8,t31213)])
theorem t15588_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,0,0,7,2] [] [] t15588 = true := by
  dsimp only [t15588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31208_ok,t31209_ok,t31210_ok,t31211_ok,t31212_ok,t31213_ok]
  decide +kernel
def t15587 : CertTree := (.branch false t31202 [(2,t31203),(4,t31204),(5,t31205),(7,t31206),(9,t31207)])
theorem t15587_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,0,7,0,2] [] [] t15587 = true := by
  dsimp only [t15587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31202_ok,t31203_ok,t31204_ok,t31205_ok,t31206_ok,t31207_ok]
  decide +kernel
def t15586 : CertTree := (.branch false t31196 [(2,t31197),(4,t31198),(5,t31199),(8,t31200),(9,t31201)])
theorem t15586_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,7,0,0,2] [] [] t15586 = true := by
  dsimp only [t15586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31196_ok,t31197_ok,t31198_ok,t31199_ok,t31200_ok,t31201_ok]
  decide +kernel
end Pure12L85
