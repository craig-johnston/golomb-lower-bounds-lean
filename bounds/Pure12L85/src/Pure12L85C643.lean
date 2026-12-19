import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t180123 : CertTree := (.conflictDup 5 8 8 11)
theorem t180123_ok : checkTreeNode 12 85 13 [2,1,0,5,10,9,8,6,12,7,4] [] [] t180123 = true := by
  decide +kernel
def t180122 : CertTree := (.conflictDup 2 4 5 7)
theorem t180122_ok : checkTreeNode 12 85 13 [2,1,12,5,10,9,8,6,0,7,4] [] [] t180122 = true := by
  decide +kernel
def t180121 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180121_ok : checkTreeNode 12 85 13 [2,1,0,5,10,9,8,6,0,7,4] [12] [] t180121 = true := by
  decide +kernel
def t180120 : CertTree := (.conflictDup 5 7 7 9)
theorem t180120_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,10,6,12,7,4] [] [] t180120 = true := by
  decide +kernel
def t180119 : CertTree := (.conflictDup 1 4 5 7)
theorem t180119_ok : checkTreeNode 12 85 13 [2,1,12,5,9,8,10,6,0,7,4] [] [] t180119 = true := by
  decide +kernel
def t180118 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180118_ok : checkTreeNode 12 85 13 [2,1,0,5,9,8,10,6,0,7,4] [12] [] t180118 = true := by
  decide +kernel
def t180117 : CertTree := (.conflictDup 5 7 7 10)
theorem t180117_ok : checkTreeNode 12 85 13 [2,1,0,5,8,10,12,6,9,7,4] [] [] t180117 = true := by
  decide +kernel
def t180116 : CertTree := (.conflictDup 0 4 8 11)
theorem t180116_ok : checkTreeNode 12 85 13 [2,1,12,5,8,10,0,6,9,7,4] [] [] t180116 = true := by
  decide +kernel
def t180115 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180115_ok : checkTreeNode 12 85 13 [2,1,0,5,8,10,0,6,9,7,4] [12] [] t180115 = true := by
  decide +kernel
def t180114 : CertTree := (.conflictDup 5 7 8 10)
theorem t180114_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,10,6,12,7,4] [] [] t180114 = true := by
  decide +kernel
def t180113 : CertTree := (.conflictDup 2 5 5 8)
theorem t180113_ok : checkTreeNode 12 85 13 [2,1,12,5,8,9,10,6,0,7,4] [] [] t180113 = true := by
  decide +kernel
def t180112 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t180112_ok : checkTreeNode 12 85 13 [2,1,0,5,8,9,10,6,0,7,4] [12] [] t180112 = true := by
  decide +kernel
def t148351 : CertTree := (.branch false t180121 [(2,t180122),(8,t180123)])
theorem t148351_ok : checkTreeNode 12 85 12 [2,1,0,5,10,9,8,6,0,7,4] [] [] t148351 = true := by
  dsimp only [t148351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180121_ok,t180122_ok,t180123_ok]
  decide +kernel
def t148350 : CertTree := (.branch false t180118 [(2,t180119),(8,t180120)])
theorem t148350_ok : checkTreeNode 12 85 12 [2,1,0,5,9,8,10,6,0,7,4] [] [] t148350 = true := by
  dsimp only [t148350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180118_ok,t180119_ok,t180120_ok]
  decide +kernel
def t148349 : CertTree := (.branch false t180115 [(2,t180116),(6,t180117)])
theorem t148349_ok : checkTreeNode 12 85 12 [2,1,0,5,8,10,0,6,9,7,4] [] [] t148349 = true := by
  dsimp only [t148349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180115_ok,t180116_ok,t180117_ok]
  decide +kernel
def t148348 : CertTree := (.branch false t180112 [(2,t180113),(8,t180114)])
theorem t148348_ok : checkTreeNode 12 85 12 [2,1,0,5,8,9,10,6,0,7,4] [] [] t148348 = true := by
  dsimp only [t148348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180112_ok,t180113_ok,t180114_ok]
  decide +kernel
def t108789 : CertTree := (.conflictDup 5 7 8 11)
theorem t108789_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,10,6,8,7,4] [] [] t108789 = true := by
  decide +kernel
def t108788 : CertTree := (.conflictDup 4 6 8 11)
theorem t108788_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,0,6,8,7,4] [] [] t108788 = true := by
  decide +kernel
def t108787 : CertTree := (.conflictDup 1 3 9 11)
theorem t108787_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,0,6,8,7,4] [] [] t108787 = true := by
  decide +kernel
def t108786 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108786_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,0,6,8,7,4] [10] [] t108786 = true := by
  decide +kernel
def t108785 : CertTree := (.conflictDup 5 7 8 10)
theorem t108785_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,8,6,10,7,4] [] [] t108785 = true := by
  decide +kernel
def t108784 : CertTree := (.advance 9 11 t148351)
theorem t108784_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,8,6,0,7,4] [] [] t108784 = true := by
  dsimp only [t108784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148351_ok]
  decide +kernel
def t108783 : CertTree := (.conflictDup 1 3 9 11)
theorem t108783_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,8,6,0,7,4] [] [] t108783 = true := by
  decide +kernel
def t108782 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108782_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,8,6,0,7,4] [10] [] t108782 = true := by
  decide +kernel
def t108781 : CertTree := (.conflictDup 6 8 8 10)
theorem t108781_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,10,6,9,7,4] [] [] t108781 = true := by
  decide +kernel
def t108780 : CertTree := (.conflictDup 3 5 7 9)
theorem t108780_ok : checkTreeNode 12 85 11 [2,1,0,5,10,8,0,6,9,7,4] [] [] t108780 = true := by
  decide +kernel
def t108779 : CertTree := (.conflictDup 1 3 9 11)
theorem t108779_ok : checkTreeNode 12 85 11 [2,1,10,5,0,8,0,6,9,7,4] [] [] t108779 = true := by
  decide +kernel
def t108778 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108778_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,0,6,9,7,4] [10] [] t108778 = true := by
  decide +kernel
def t108777 : CertTree := (.conflictDup 5 7 8 10)
theorem t108777_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,9,6,10,7,4] [] [] t108777 = true := by
  decide +kernel
def t108776 : CertTree := (.conflictDup 3 5 6 8)
theorem t108776_ok : checkTreeNode 12 85 11 [2,1,0,5,10,8,9,6,0,7,4] [] [] t108776 = true := by
  decide +kernel
def t108775 : CertTree := (.conflictDup 1 3 9 11)
theorem t108775_ok : checkTreeNode 12 85 11 [2,1,10,5,0,8,9,6,0,7,4] [] [] t108775 = true := by
  decide +kernel
def t108774 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108774_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,9,6,0,7,4] [10] [] t108774 = true := by
  decide +kernel
def t108773 : CertTree := (.conflictDup 4 6 8 10)
theorem t108773_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,6,10,7,4] [] [] t108773 = true := by
  decide +kernel
def t108772 : CertTree := (.advance 9 11 t148350)
theorem t108772_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,10,6,0,7,4] [] [] t108772 = true := by
  dsimp only [t108772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148350_ok]
  decide +kernel
def t108771 : CertTree := (.conflictDup 1 3 9 11)
theorem t108771_ok : checkTreeNode 12 85 11 [2,1,10,5,9,8,0,6,0,7,4] [] [] t108771 = true := by
  decide +kernel
def t108770 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108770_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,6,0,7,4] [10] [] t108770 = true := by
  decide +kernel
def t108769 : CertTree := (.conflictDup 6 8 8 10)
theorem t108769_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,10,6,9,7,4] [] [] t108769 = true := by
  decide +kernel
def t108768 : CertTree := (.advance 9 11 t148349)
theorem t108768_ok : checkTreeNode 12 85 11 [2,1,0,5,8,10,0,6,9,7,4] [] [] t108768 = true := by
  dsimp only [t108768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148349_ok]
  decide +kernel
def t108767 : CertTree := (.conflictDup 1 3 9 11)
theorem t108767_ok : checkTreeNode 12 85 11 [2,1,10,5,8,0,0,6,9,7,4] [] [] t108767 = true := by
  decide +kernel
def t108766 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108766_ok : checkTreeNode 12 85 11 [2,1,0,5,8,0,0,6,9,7,4] [10] [] t108766 = true := by
  decide +kernel
def t108765 : CertTree := (.conflictDup 4 6 8 10)
theorem t108765_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,0,6,10,7,4] [] [] t108765 = true := by
  decide +kernel
def t108764 : CertTree := (.advance 9 11 t148348)
theorem t108764_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,10,6,0,7,4] [] [] t108764 = true := by
  dsimp only [t108764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148348_ok]
  decide +kernel
def t108763 : CertTree := (.conflictDup 1 3 9 11)
theorem t108763_ok : checkTreeNode 12 85 11 [2,1,10,5,8,9,0,6,0,7,4] [] [] t108763 = true := by
  decide +kernel
def t108762 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108762_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,0,6,0,7,4] [10] [] t108762 = true := by
  decide +kernel
def t108761 : CertTree := (.dual 16 [(1,p 0x4c831441882c518828c2),(1,p 0x44731431882c418820c2)] [])
theorem t108761_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,10,6,7,8,4] [] [] t108761 = true := by
  decide +kernel
def t108760 : CertTree := (.conflictDup 4 6 8 11)
theorem t108760_ok : checkTreeNode 12 85 11 [2,1,0,5,9,10,0,6,7,8,4] [] [] t108760 = true := by
  decide +kernel
def t108759 : CertTree := (.conflictDup 2 4 8 10)
theorem t108759_ok : checkTreeNode 12 85 11 [2,1,10,5,9,0,0,6,7,8,4] [] [] t108759 = true := by
  decide +kernel
def t108758 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108758_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,0,6,7,8,4] [10] [] t108758 = true := by
  decide +kernel
def t108757 : CertTree := (.conflictDup 3 5 9 11)
theorem t108757_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,6,7,10,4] [] [] t108757 = true := by
  decide +kernel
def t108756 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t108756_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,10,6,7,0,4] [] [] t108756 = true := by
  decide +kernel
def t108755 : CertTree := (.conflictDup 0 3 7 9)
theorem t108755_ok : checkTreeNode 12 85 11 [2,1,10,5,9,8,0,6,7,0,4] [] [] t108755 = true := by
  decide +kernel
def t108754 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t108754_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,6,7,0,4] [10] [] t108754 = true := by
  decide +kernel
def t108753 : CertTree := (.conflictDup 5 8 8 11)
theorem t108753_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,6,10,8,4] [] [] t108753 = true := by
  decide +kernel
def t108752 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t108752_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,7,6,0,8,4] [] [] t108752 = true := by
  decide +kernel
def t108751 : CertTree := (.conflictDup 0 3 6 8)
theorem t108751_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,7,6,0,8,4] [] [] t108751 = true := by
  decide +kernel
def t108750 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108750_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,6,0,8,4] [10] [] t108750 = true := by
  decide +kernel
def t108749 : CertTree := (.conflictDup 5 7 8 10)
theorem t108749_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,10,6,9,8,4] [] [] t108749 = true := by
  decide +kernel
def t108748 : CertTree := (.conflictDup 4 6 8 10)
theorem t108748_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,0,6,9,8,4] [] [] t108748 = true := by
  decide +kernel
def t108747 : CertTree := (.conflictDup 2 4 7 9)
theorem t108747_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,0,6,9,8,4] [] [] t108747 = true := by
  decide +kernel
def t108746 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108746_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,0,6,9,8,4] [10] [] t108746 = true := by
  decide +kernel
def t108745 : CertTree := (.conflictDup 5 8 8 11)
theorem t108745_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,6,10,8,4] [] [] t108745 = true := by
  decide +kernel
def t108744 : CertTree := (.conflictDup 3 5 6 8)
theorem t108744_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,9,6,0,8,4] [] [] t108744 = true := by
  decide +kernel
def t108743 : CertTree := (.conflictDup 2 4 6 8)
theorem t108743_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,9,6,0,8,4] [] [] t108743 = true := by
  decide +kernel
def t108742 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108742_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,6,0,8,4] [10] [] t108742 = true := by
  decide +kernel
def t108741 : CertTree := (.conflictDup 4 6 7 9)
theorem t108741_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,0,6,10,8,4] [] [] t108741 = true := by
  decide +kernel
def t108740 : CertTree := (.conflictDup 4 6 6 8)
theorem t108740_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,10,6,0,8,4] [] [] t108740 = true := by
  decide +kernel
def t108739 : CertTree := (.conflictDup 1 4 4 6)
theorem t108739_ok : checkTreeNode 12 85 11 [2,1,10,5,9,7,0,6,0,8,4] [] [] t108739 = true := by
  decide +kernel
def t108738 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t108738_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,0,6,0,8,4] [10] [] t108738 = true := by
  decide +kernel
def t108737 : CertTree := (.conflictDup 5 7 8 10)
theorem t108737_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,10,6,8,9,4] [] [] t108737 = true := by
  decide +kernel
def t108736 : CertTree := (.conflictDup 4 6 8 10)
theorem t108736_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,0,6,8,9,4] [] [] t108736 = true := by
  decide +kernel
def t108735 : CertTree := (.conflictDup 0 3 9 11)
theorem t108735_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,0,6,8,9,4] [] [] t108735 = true := by
  decide +kernel
def t108734 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108734_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,0,6,8,9,4] [10] [] t108734 = true := by
  decide +kernel
def t108733 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t108733_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,8,6,10,9,4] [] [] t108733 = true := by
  decide +kernel
def t108732 : CertTree := (.conflictDup 3 5 5 7)
theorem t108732_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,8,6,0,9,4] [] [] t108732 = true := by
  decide +kernel
def t108731 : CertTree := (.conflictDup 0 3 9 11)
theorem t108731_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,8,6,0,9,4] [] [] t108731 = true := by
  decide +kernel
def t108730 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t108730_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,8,6,0,9,4] [10] [] t108730 = true := by
  decide +kernel
def t70721 : CertTree := (.conflictDup 6 8 8 10)
theorem t70721_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,9,6,8,7,4] [] [] t70721 = true := by
  decide +kernel
def t70720 : CertTree := (.branch false t108786 [(2,t108787),(4,t108788),(6,t108789)])
theorem t70720_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,0,6,8,7,4] [] [] t70720 = true := by
  dsimp only [t70720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108786_ok,t108787_ok,t108788_ok,t108789_ok]
  decide +kernel
def t70719 : CertTree := (.conflictDup 3 5 7 9)
theorem t70719_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,0,6,8,7,4] [] [] t70719 = true := by
  decide +kernel
def t70718 : CertTree := (.conflictDup 1 4 8 10)
theorem t70718_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,0,6,8,7,4] [] [] t70718 = true := by
  decide +kernel
def t70717 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t70717_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,0,6,8,7,4] [9] [] t70717 = true := by
  decide +kernel
def t70716 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t70716_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,6,9,7,4] [] [] t70716 = true := by
  decide +kernel
def t70715 : CertTree := (.branch false t108782 [(2,t108783),(4,t108784),(8,t108785)])
theorem t70715_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,8,6,0,7,4] [] [] t70715 = true := by
  dsimp only [t70715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108782_ok,t108783_ok,t108784_ok,t108785_ok]
  decide +kernel
def t70714 : CertTree := (.conflictDup 3 5 6 8)
theorem t70714_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,8,6,0,7,4] [] [] t70714 = true := by
  decide +kernel
def t70713 : CertTree := (.conflictDup 2 4 6 8)
theorem t70713_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,8,6,0,7,4] [] [] t70713 = true := by
  decide +kernel
def t70712 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70712_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,6,0,7,4] [9] [] t70712 = true := by
  decide +kernel
def t70711 : CertTree := (.branch false t108778 [(2,t108779),(4,t108780),(6,t108781)])
theorem t70711_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,6,9,7,4] [] [] t70711 = true := by
  dsimp only [t70711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108778_ok,t108779_ok,t108780_ok,t108781_ok]
  decide +kernel
def t70710 : CertTree := (.branch false t108774 [(2,t108775),(4,t108776),(8,t108777)])
theorem t70710_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,6,0,7,4] [] [] t70710 = true := by
  dsimp only [t70710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108774_ok,t108775_ok,t108776_ok,t108777_ok]
  decide +kernel
def t70709 : CertTree := (.branch false t108770 [(2,t108771),(6,t108772),(8,t108773)])
theorem t70709_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,6,0,7,4] [] [] t70709 = true := by
  dsimp only [t70709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108770_ok,t108771_ok,t108772_ok,t108773_ok]
  decide +kernel
def t70708 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t70708_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,6,0,7,4] [] [] t70708 = true := by
  decide +kernel
def t70707 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70707_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,6,0,7,4] [9] [] t70707 = true := by
  decide +kernel
def t70706 : CertTree := (.branch false t108766 [(2,t108767),(5,t108768),(6,t108769)])
theorem t70706_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,0,6,9,7,4] [] [] t70706 = true := by
  dsimp only [t70706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108766_ok,t108767_ok,t108768_ok,t108769_ok]
  decide +kernel
def t70705 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t70705_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,9,6,0,7,4] [] [] t70705 = true := by
  decide +kernel
def t70704 : CertTree := (.branch false t108762 [(2,t108763),(6,t108764),(8,t108765)])
theorem t70704_ok : checkTreeNode 12 85 10 [2,1,0,5,8,9,0,6,0,7,4] [] [] t70704 = true := by
  dsimp only [t70704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108762_ok,t108763_ok,t108764_ok,t108765_ok]
  decide +kernel
def t70703 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t70703_ok : checkTreeNode 12 85 10 [2,1,9,5,8,0,0,6,0,7,4] [] [] t70703 = true := by
  decide +kernel
def t70702 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t70702_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,0,6,0,7,4] [9] [] t70702 = true := by
  decide +kernel
def t70701 : CertTree := (.conflictDup 6 8 8 10)
theorem t70701_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,9,6,7,8,4] [] [] t70701 = true := by
  decide +kernel
def t70700 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t70700_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,0,6,7,8,4] [] [] t70700 = true := by
  decide +kernel
def t70699 : CertTree := (.branch false t108758 [(2,t108759),(5,t108760),(6,t108761)])
theorem t70699_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,0,6,7,8,4] [] [] t70699 = true := by
  dsimp only [t70699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108758_ok,t108759_ok,t108760_ok,t108761_ok]
  decide +kernel
def t70698 : CertTree := (.conflictDup 0 3 9 11)
theorem t70698_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,0,6,7,8,4] [] [] t70698 = true := by
  decide +kernel
def t70697 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t70697_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,0,6,7,8,4] [9] [] t70697 = true := by
  decide +kernel
def t70696 : CertTree := (.conflictDup 7 9 9 11)
theorem t70696_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,6,7,9,4] [] [] t70696 = true := by
  decide +kernel
def t70695 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70695_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,6,7,0,4] [] [] t70695 = true := by
  decide +kernel
def t70694 : CertTree := (.branch false t108754 [(2,t108755),(6,t108756),(9,t108757)])
theorem t70694_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,6,7,0,4] [] [] t70694 = true := by
  dsimp only [t70694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108754_ok,t108755_ok,t108756_ok,t108757_ok]
  decide +kernel
def t70693 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t70693_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,6,7,0,4] [] [] t70693 = true := by
  decide +kernel
def t70692 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t70692_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,6,7,0,4] [9] [] t70692 = true := by
  decide +kernel
def t70691 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t70691_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,6,9,8,4] [] [] t70691 = true := by
  decide +kernel
def t70690 : CertTree := (.branch false t108750 [(2,t108751),(4,t108752),(8,t108753)])
theorem t70690_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,7,6,0,8,4] [] [] t70690 = true := by
  dsimp only [t70690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108750_ok,t108751_ok,t108752_ok,t108753_ok]
  decide +kernel
def t70689 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t70689_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,7,6,0,8,4] [] [] t70689 = true := by
  decide +kernel
def t70688 : CertTree := (.conflictDup 0 3 9 11)
theorem t70688_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,7,6,0,8,4] [] [] t70688 = true := by
  decide +kernel
def t70687 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t70687_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,6,0,8,4] [9] [] t70687 = true := by
  decide +kernel
def t70686 : CertTree := (.conflictDup 6 8 9 11)
theorem t70686_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,6,0,9,4] [] [] t70686 = true := by
  decide +kernel
def t70685 : CertTree := (.conflictDup 5 7 7 9)
theorem t70685_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,6,9,0,4] [] [] t70685 = true := by
  decide +kernel
def t70684 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t70684_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,7,6,0,0,4] [] [] t70684 = true := by
  decide +kernel
def t70683 : CertTree := (.conflictDup 1 4 5 7)
theorem t70683_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,7,6,0,0,4] [] [] t70683 = true := by
  decide +kernel
def t70682 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70682_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,6,0,0,4] [9] [] t70682 = true := by
  decide +kernel
def t70681 : CertTree := (.branch false t108746 [(2,t108747),(4,t108748),(6,t108749)])
theorem t70681_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,6,9,8,4] [] [] t70681 = true := by
  dsimp only [t70681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108746_ok,t108747_ok,t108748_ok,t108749_ok]
  decide +kernel
def t70680 : CertTree := (.branch false t108742 [(2,t108743),(4,t108744),(8,t108745)])
theorem t70680_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,6,0,8,4] [] [] t70680 = true := by
  dsimp only [t70680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108742_ok,t108743_ok,t108744_ok,t108745_ok]
  decide +kernel
def t70679 : CertTree := (.branch false t108738 [(2,t108739),(6,t108740),(8,t108741)])
theorem t70679_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,6,0,8,4] [] [] t70679 = true := by
  dsimp only [t70679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108738_ok,t108739_ok,t108740_ok,t108741_ok]
  decide +kernel
def t70678 : CertTree := (.conflictDup 0 3 9 11)
theorem t70678_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,6,0,8,4] [] [] t70678 = true := by
  decide +kernel
def t70677 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t70677_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,6,0,8,4] [9] [] t70677 = true := by
  decide +kernel
def t70676 : CertTree := (.branch false t108734 [(2,t108735),(4,t108736),(6,t108737)])
theorem t70676_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,6,8,9,4] [] [] t70676 = true := by
  dsimp only [t70676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108734_ok,t108735_ok,t108736_ok,t108737_ok]
  decide +kernel
def t70675 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70675_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,6,8,0,4] [] [] t70675 = true := by
  decide +kernel
def t70674 : CertTree := (.conflictDup 3 5 7 9)
theorem t70674_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,6,8,0,4] [] [] t70674 = true := by
  decide +kernel
def t70673 : CertTree := (.conflictDup 2 4 7 9)
theorem t70673_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,6,8,0,4] [] [] t70673 = true := by
  decide +kernel
def t70672 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t70672_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,6,8,0,4] [9] [] t70672 = true := by
  decide +kernel
def t70671 : CertTree := (.branch false t108730 [(2,t108731),(4,t108732),(8,t108733)])
theorem t70671_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,6,0,9,4] [] [] t70671 = true := by
  dsimp only [t70671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108730_ok,t108731_ok,t108732_ok,t108733_ok]
  decide +kernel
def t70670 : CertTree := (.conflictDup 5 7 7 9)
theorem t70670_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,6,9,0,4] [] [] t70670 = true := by
  decide +kernel
def t70669 : CertTree := (.conflictDup 3 5 6 8)
theorem t70669_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,8,6,0,0,4] [] [] t70669 = true := by
  decide +kernel
def t70668 : CertTree := (.conflictDup 2 4 6 8)
theorem t70668_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,8,6,0,0,4] [] [] t70668 = true := by
  decide +kernel
def t70667 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t70667_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,6,0,0,4] [9] [] t70667 = true := by
  decide +kernel
def t38025 : CertTree := (.branch false t70717 [(2,t70718),(4,t70719),(5,t70720),(6,t70721)])
theorem t38025_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,6,8,7,4] [] [] t38025 = true := by
  dsimp only [t38025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70717_ok,t70718_ok,t70719_ok,t70720_ok,t70721_ok]
  decide +kernel
def t38024 : CertTree := (.branch false t70712 [(2,t70713),(4,t70714),(5,t70715),(8,t70716)])
theorem t38024_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,6,0,7,4] [] [] t38024 = true := by
  dsimp only [t38024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70712_ok,t70713_ok,t70714_ok,t70715_ok,t70716_ok]
  decide +kernel
def t38023 : CertTree := (.branch false t70707 [(2,t70708),(4,t70709),(6,t70710),(8,t70711)])
theorem t38023_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,6,0,7,4] [] [] t38023 = true := by
  dsimp only [t38023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70707_ok,t70708_ok,t70709_ok,t70710_ok,t70711_ok]
  decide +kernel
def t38022 : CertTree := (.branch false t70702 [(2,t70703),(5,t70704),(6,t70705),(8,t70706)])
theorem t38022_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,6,0,7,4] [] [] t38022 = true := by
  dsimp only [t38022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70702_ok,t70703_ok,t70704_ok,t70705_ok,t70706_ok]
  decide +kernel
def t38021 : CertTree := (.conflictDup 0 3 9 11)
theorem t38021_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,6,0,7,4] [] [] t38021 = true := by
  decide +kernel
def t38020 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t38020_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,6,0,7,4] [8] [] t38020 = true := by
  decide +kernel
def t38019 : CertTree := (.branch false t70697 [(2,t70698),(4,t70699),(5,t70700),(6,t70701)])
theorem t38019_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,6,7,8,4] [] [] t38019 = true := by
  dsimp only [t38019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70697_ok,t70698_ok,t70699_ok,t70700_ok,t70701_ok]
  decide +kernel
def t38018 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38018_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,6,7,0,4] [] [] t38018 = true := by
  decide +kernel
def t38017 : CertTree := (.branch false t70692 [(2,t70693),(4,t70694),(6,t70695),(9,t70696)])
theorem t38017_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,6,7,0,4] [] [] t38017 = true := by
  dsimp only [t38017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70692_ok,t70693_ok,t70694_ok,t70695_ok,t70696_ok]
  decide +kernel
def t38016 : CertTree := (.conflictDup 3 5 7 9)
theorem t38016_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,6,7,0,4] [] [] t38016 = true := by
  decide +kernel
def t38015 : CertTree := (.conflictDup 2 4 7 9)
theorem t38015_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,6,7,0,4] [] [] t38015 = true := by
  decide +kernel
def t38014 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t38014_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,6,7,0,4] [8] [] t38014 = true := by
  decide +kernel
def t38013 : CertTree := (.branch false t70687 [(2,t70688),(4,t70689),(5,t70690),(8,t70691)])
theorem t38013_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,6,0,8,4] [] [] t38013 = true := by
  dsimp only [t38013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70687_ok,t70688_ok,t70689_ok,t70690_ok,t70691_ok]
  decide +kernel
def t38012 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38012_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,6,8,0,4] [] [] t38012 = true := by
  decide +kernel
def t38011 : CertTree := (.branch false t70682 [(2,t70683),(4,t70684),(8,t70685),(9,t70686)])
theorem t38011_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,7,6,0,0,4] [] [] t38011 = true := by
  dsimp only [t38011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70682_ok,t70683_ok,t70684_ok,t70685_ok,t70686_ok]
  decide +kernel
def t38010 : CertTree := (.conflictDup 3 5 6 8)
theorem t38010_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,7,6,0,0,4] [] [] t38010 = true := by
  decide +kernel
def t38009 : CertTree := (.conflictDup 2 4 6 8)
theorem t38009_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,7,6,0,0,4] [] [] t38009 = true := by
  decide +kernel
def t38008 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t38008_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,6,0,0,4] [8] [] t38008 = true := by
  decide +kernel
def t38007 : CertTree := (.branch false t70677 [(2,t70678),(4,t70679),(6,t70680),(8,t70681)])
theorem t38007_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,6,0,8,4] [] [] t38007 = true := by
  dsimp only [t38007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70677_ok,t70678_ok,t70679_ok,t70680_ok,t70681_ok]
  decide +kernel
def t38006 : CertTree := (.branch false t70672 [(2,t70673),(4,t70674),(6,t70675),(9,t70676)])
theorem t38006_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,6,8,0,4] [] [] t38006 = true := by
  dsimp only [t38006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70672_ok,t70673_ok,t70674_ok,t70675_ok,t70676_ok]
  decide +kernel
def t38005 : CertTree := (.branch false t70667 [(2,t70668),(4,t70669),(8,t70670),(9,t70671)])
theorem t38005_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,8,6,0,0,4] [] [] t38005 = true := by
  dsimp only [t38005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70667_ok,t70668_ok,t70669_ok,t70670_ok,t70671_ok]
  decide +kernel
def t38004 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t38004_ok : checkTreeNode 12 85 9 [2,1,0,5,8,7,0,6,0,0,4] [] [] t38004 = true := by
  decide +kernel
def t38003 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t38003_ok : checkTreeNode 12 85 9 [2,1,8,5,0,7,0,6,0,0,4] [] [] t38003 = true := by
  decide +kernel
def t38002 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t38002_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,6,0,0,4] [8] [] t38002 = true := by
  decide +kernel
def t38001 : CertTree := (.conflictDup 3 5 9 11)
theorem t38001_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,6,0,8,4] [] [] t38001 = true := by
  decide +kernel
def t38000 : CertTree := (.dual 10000 [(741,p 0x172d4916a4154c831439882c518828c2),(370,p 0x172d4916a41344731439882c518828c2),(741,p 0xa528318c)] [])
theorem t38000_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,6,8,0,4] [] [] t38000 = true := by
  decide +kernel
def t37999 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t37999_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,8,6,0,0,4] [] [] t37999 = true := by
  decide +kernel
def t37998 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t37998_ok : checkTreeNode 12 85 9 [2,1,0,5,7,8,0,6,0,0,4] [] [] t37998 = true := by
  decide +kernel
def t37997 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t37997_ok : checkTreeNode 12 85 9 [2,1,8,5,7,0,0,6,0,0,4] [] [] t37997 = true := by
  decide +kernel
def t37996 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t37996_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,6,0,0,4] [8] [] t37996 = true := by
  decide +kernel
def t19070 : CertTree := (.branch false t38020 [(2,t38021),(4,t38022),(5,t38023),(6,t38024),(8,t38025)])
theorem t19070_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,6,0,7,4] [] [] t19070 = true := by
  dsimp only [t19070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38020_ok,t38021_ok,t38022_ok,t38023_ok,t38024_ok,t38025_ok]
  decide +kernel
def t19069 : CertTree := (.branch false t38014 [(2,t38015),(4,t38016),(5,t38017),(6,t38018),(9,t38019)])
theorem t19069_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,6,7,0,4] [] [] t19069 = true := by
  dsimp only [t19069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38014_ok,t38015_ok,t38016_ok,t38017_ok,t38018_ok,t38019_ok]
  decide +kernel
def t19068 : CertTree := (.branch false t38008 [(2,t38009),(4,t38010),(5,t38011),(8,t38012),(9,t38013)])
theorem t19068_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,7,6,0,0,4] [] [] t19068 = true := by
  dsimp only [t19068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38008_ok,t38009_ok,t38010_ok,t38011_ok,t38012_ok,t38013_ok]
  decide +kernel
def t19067 : CertTree := (.branch false t38002 [(2,t38003),(4,t38004),(6,t38005),(8,t38006),(9,t38007)])
theorem t19067_ok : checkTreeNode 12 85 8 [2,1,0,5,0,7,0,6,0,0,4] [] [] t19067 = true := by
  dsimp only [t19067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38002_ok,t38003_ok,t38004_ok,t38005_ok,t38006_ok,t38007_ok]
  decide +kernel
def t19066 : CertTree := (.branch false t37996 [(2,t37997),(5,t37998),(6,t37999),(8,t38000),(9,t38001)])
theorem t19066_ok : checkTreeNode 12 85 8 [2,1,0,5,7,0,0,6,0,0,4] [] [] t19066 = true := by
  dsimp only [t19066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37996_ok,t37997_ok,t37998_ok,t37999_ok,t38000_ok,t38001_ok]
  decide +kernel
def t19065 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t19065_ok : checkTreeNode 12 85 8 [2,1,7,5,0,0,0,6,0,0,4] [] [] t19065 = true := by
  decide +kernel
def t19064 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t19064_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,6,0,0,4] [7] [] t19064 = true := by
  decide +kernel
def t8849 : CertTree := (.branch false t19064 [(2,t19065),(4,t19066),(5,t19067),(6,t19068),(8,t19069),(9,t19070)])
theorem t8849_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,6,0,0,4] [] [] t8849 = true := by
  dsimp only [t8849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19064_ok,t19065_ok,t19066_ok,t19067_ok,t19068_ok,t19069_ok,t19070_ok]
  decide +kernel
end Pure12L85
