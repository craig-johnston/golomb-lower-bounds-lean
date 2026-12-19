import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199927 : CertTree := (.conflictDup 3 5 8 11)
theorem t199927_ok : checkTreeNode 12 85 14 [3,1,0,6,13,7,5,11,9,8,2] [] [] t199927 = true := by
  decide +kernel
def t199926 : CertTree := (.conflictDup 2 4 8 11)
theorem t199926_ok : checkTreeNode 12 85 14 [3,1,13,6,0,7,5,11,9,8,2] [] [] t199926 = true := by
  decide +kernel
def t199925 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199925_ok : checkTreeNode 12 85 14 [3,1,0,6,0,7,5,11,9,8,2] [13] [] t199925 = true := by
  decide +kernel
def t199924 : CertTree := (.conflictDup 4 7 8 11)
theorem t199924_ok : checkTreeNode 12 85 14 [3,1,0,6,11,7,5,9,13,8,2] [] [] t199924 = true := by
  decide +kernel
def t199923 : CertTree := (.conflictDup 1 3 6 8)
theorem t199923_ok : checkTreeNode 12 85 14 [3,1,13,6,11,7,5,9,0,8,2] [] [] t199923 = true := by
  decide +kernel
def t199922 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199922_ok : checkTreeNode 12 85 14 [3,1,0,6,11,7,5,9,0,8,2] [13] [] t199922 = true := by
  decide +kernel
def t199921 : CertTree := (.conflictDup 2 4 8 11)
theorem t199921_ok : checkTreeNode 12 85 14 [3,1,11,10,9,5,0,7,13,6,2] [] [] t199921 = true := by
  decide +kernel
def t199920 : CertTree := (.conflictDup 0 4 5 8)
theorem t199920_ok : checkTreeNode 12 85 14 [3,1,11,10,9,5,13,7,0,6,2] [] [] t199920 = true := by
  decide +kernel
def t199919 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t199919_ok : checkTreeNode 12 85 14 [3,1,11,10,9,5,0,7,0,6,2] [13] [] t199919 = true := by
  decide +kernel
def t199918 : CertTree := (.conflictDup 3 5 8 11)
theorem t199918_ok : checkTreeNode 12 85 14 [3,1,10,9,12,5,0,7,13,6,2] [] [] t199918 = true := by
  decide +kernel
def t199917 : CertTree := (.conflictDup 1 4 6 8)
theorem t199917_ok : checkTreeNode 12 85 14 [3,1,10,9,12,5,13,7,0,6,2] [] [] t199917 = true := by
  decide +kernel
def t199916 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t199916_ok : checkTreeNode 12 85 14 [3,1,10,9,12,5,0,7,0,6,2] [13] [] t199916 = true := by
  decide +kernel
def t182771 : CertTree := (.branch false t199925 [(2,t199926),(4,t199927)])
theorem t182771_ok : checkTreeNode 12 85 13 [3,1,0,6,0,7,5,11,9,8,2] [] [] t182771 = true := by
  dsimp only [t182771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199925_ok,t199926_ok,t199927_ok]
  decide +kernel
def t182770 : CertTree := (.branch false t199922 [(2,t199923),(8,t199924)])
theorem t182770_ok : checkTreeNode 12 85 13 [3,1,0,6,11,7,5,9,0,8,2] [] [] t182770 = true := by
  dsimp only [t182770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199922_ok,t199923_ok,t199924_ok]
  decide +kernel
def t182769 : CertTree := (.conflictDup 4 6 8 11)
theorem t182769_ok : checkTreeNode 12 85 13 [3,1,0,6,7,12,5,11,9,8,2] [] [] t182769 = true := by
  decide +kernel
def t182768 : CertTree := (.conflictDup 1 4 8 11)
theorem t182768_ok : checkTreeNode 12 85 13 [3,1,12,6,7,0,5,11,9,8,2] [] [] t182768 = true := by
  decide +kernel
def t182767 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182767_ok : checkTreeNode 12 85 13 [3,1,0,6,7,0,5,11,9,8,2] [12] [] t182767 = true := by
  decide +kernel
def t182766 : CertTree := (.conflictDup 6 8 8 10)
theorem t182766_ok : checkTreeNode 12 85 13 [3,1,0,6,7,11,5,12,9,8,2] [] [] t182766 = true := by
  decide +kernel
def t182765 : CertTree := (.conflictDup 1 4 8 11)
theorem t182765_ok : checkTreeNode 12 85 13 [3,1,12,6,7,11,5,0,9,8,2] [] [] t182765 = true := by
  decide +kernel
def t182764 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182764_ok : checkTreeNode 12 85 13 [3,1,0,6,7,11,5,0,9,8,2] [12] [] t182764 = true := by
  decide +kernel
def t182763 : CertTree := (.conflictDup 3 7 7 10)
theorem t182763_ok : checkTreeNode 12 85 13 [3,1,0,6,7,11,5,9,12,8,2] [] [] t182763 = true := by
  decide +kernel
def t182762 : CertTree := (.conflictDup 2 5 5 8)
theorem t182762_ok : checkTreeNode 12 85 13 [3,1,12,6,7,11,5,9,0,8,2] [] [] t182762 = true := by
  decide +kernel
def t182761 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182761_ok : checkTreeNode 12 85 13 [3,1,0,6,7,11,5,9,0,8,2] [12] [] t182761 = true := by
  decide +kernel
def t182760 : CertTree := (.conflictDup 3 5 7 10)
theorem t182760_ok : checkTreeNode 12 85 13 [3,1,0,11,12,5,9,10,7,6,2] [] [] t182760 = true := by
  decide +kernel
def t182759 : CertTree := (.conflictDup 1 3 8 10)
theorem t182759_ok : checkTreeNode 12 85 13 [3,1,12,11,0,5,9,10,7,6,2] [] [] t182759 = true := by
  decide +kernel
def t182758 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182758_ok : checkTreeNode 12 85 13 [3,1,0,11,0,5,9,10,7,6,2] [12] [] t182758 = true := by
  decide +kernel
def t182757 : CertTree := (.conflictDup 4 7 7 11)
theorem t182757_ok : checkTreeNode 12 85 13 [3,1,0,10,12,5,9,11,7,6,2] [] [] t182757 = true := by
  decide +kernel
def t182756 : CertTree := (.conflictDup 1 3 8 10)
theorem t182756_ok : checkTreeNode 12 85 13 [3,1,12,10,0,5,9,11,7,6,2] [] [] t182756 = true := by
  decide +kernel
def t182755 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182755_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,9,11,7,6,2] [12] [] t182755 = true := by
  decide +kernel
def t182754 : CertTree := (.conflictDup 4 7 7 10)
theorem t182754_ok : checkTreeNode 12 85 13 [3,1,0,10,11,5,9,12,7,6,2] [] [] t182754 = true := by
  decide +kernel
def t182753 : CertTree := (.conflictDup 1 3 8 10)
theorem t182753_ok : checkTreeNode 12 85 13 [3,1,12,10,11,5,9,0,7,6,2] [] [] t182753 = true := by
  decide +kernel
def t182752 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182752_ok : checkTreeNode 12 85 13 [3,1,0,10,11,5,9,0,7,6,2] [12] [] t182752 = true := by
  decide +kernel
def t182751 : CertTree := (.conflictDup 4 7 7 10)
theorem t182751_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,11,12,7,6,2] [] [] t182751 = true := by
  decide +kernel
def t182750 : CertTree := (.conflictDup 1 3 8 10)
theorem t182750_ok : checkTreeNode 12 85 13 [3,1,12,10,9,5,11,0,7,6,2] [] [] t182750 = true := by
  decide +kernel
def t182749 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182749_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,11,0,7,6,2] [12] [] t182749 = true := by
  decide +kernel
def t182748 : CertTree := (.conflictDup 4 6 7 9)
theorem t182748_ok : checkTreeNode 12 85 13 [3,1,0,9,12,5,11,10,7,6,2] [] [] t182748 = true := by
  decide +kernel
def t182747 : CertTree := (.conflictDup 1 3 8 10)
theorem t182747_ok : checkTreeNode 12 85 13 [3,1,12,9,0,5,11,10,7,6,2] [] [] t182747 = true := by
  decide +kernel
def t182746 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182746_ok : checkTreeNode 12 85 13 [3,1,0,9,0,5,11,10,7,6,2] [12] [] t182746 = true := by
  decide +kernel
def t182745 : CertTree := (.conflictDup 4 6 8 10)
theorem t182745_ok : checkTreeNode 12 85 13 [3,1,0,10,12,5,9,7,11,6,2] [] [] t182745 = true := by
  decide +kernel
def t182744 : CertTree := (.conflictDup 0 4 7 11)
theorem t182744_ok : checkTreeNode 12 85 13 [3,1,12,10,0,5,9,7,11,6,2] [] [] t182744 = true := by
  decide +kernel
def t182743 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182743_ok : checkTreeNode 12 85 13 [3,1,0,10,0,5,9,7,11,6,2] [12] [] t182743 = true := by
  decide +kernel
def t182742 : CertTree := (.conflictDup 3 5 8 11)
theorem t182742_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,10,7,12,6,2] [] [] t182742 = true := by
  decide +kernel
def t182741 : CertTree := (.conflictDup 1 4 4 7)
theorem t182741_ok : checkTreeNode 12 85 13 [3,1,12,11,9,5,10,7,0,6,2] [] [] t182741 = true := by
  decide +kernel
def t182740 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182740_ok : checkTreeNode 12 85 13 [3,1,0,11,9,5,10,7,0,6,2] [12] [] t182740 = true := by
  decide +kernel
def t182739 : CertTree := (.conflictDup 6 8 8 10)
theorem t182739_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,11,7,12,6,2] [] [] t182739 = true := by
  decide +kernel
def t182738 : CertTree := (.conflictDup 1 4 5 8)
theorem t182738_ok : checkTreeNode 12 85 13 [3,1,12,10,9,5,11,7,0,6,2] [] [] t182738 = true := by
  decide +kernel
def t182737 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182737_ok : checkTreeNode 12 85 13 [3,1,0,10,9,5,11,7,0,6,2] [12] [] t182737 = true := by
  decide +kernel
def t182736 : CertTree := (.branch false t199919 [(6,t199920),(8,t199921)])
theorem t182736_ok : checkTreeNode 12 85 13 [3,1,11,10,9,5,0,7,0,6,2] [] [] t182736 = true := by
  dsimp only [t182736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199919_ok,t199920_ok,t199921_ok]
  decide +kernel
def t182735 : CertTree := (.conflictDup 3 5 8 11)
theorem t182735_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,10,7,12,6,2] [] [] t182735 = true := by
  decide +kernel
def t182734 : CertTree := (.conflictDup 1 4 5 8)
theorem t182734_ok : checkTreeNode 12 85 13 [3,1,12,9,11,5,10,7,0,6,2] [] [] t182734 = true := by
  decide +kernel
def t182733 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182733_ok : checkTreeNode 12 85 13 [3,1,0,9,11,5,10,7,0,6,2] [12] [] t182733 = true := by
  decide +kernel
def t182732 : CertTree := (.conflictDup 6 8 8 10)
theorem t182732_ok : checkTreeNode 12 85 13 [3,1,0,9,10,5,11,7,12,6,2] [] [] t182732 = true := by
  decide +kernel
def t182731 : CertTree := (.conflictDup 0 3 5 7)
theorem t182731_ok : checkTreeNode 12 85 13 [3,1,12,9,10,5,11,7,0,6,2] [] [] t182731 = true := by
  decide +kernel
def t182730 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182730_ok : checkTreeNode 12 85 13 [3,1,0,9,10,5,11,7,0,6,2] [12] [] t182730 = true := by
  decide +kernel
def t182729 : CertTree := (.conflictDup 1 4 8 11)
theorem t182729_ok : checkTreeNode 12 85 13 [3,1,10,9,0,5,0,7,12,6,2] [] [] t182729 = true := by
  decide +kernel
def t182728 : CertTree := (.conflictDup 2 4 6 8)
theorem t182728_ok : checkTreeNode 12 85 13 [3,1,10,9,0,5,12,7,0,6,2] [] [] t182728 = true := by
  decide +kernel
def t182727 : CertTree := (.branch false t199916 [(6,t199917),(8,t199918)])
theorem t182727_ok : checkTreeNode 12 85 13 [3,1,10,9,12,5,0,7,0,6,2] [] [] t182727 = true := by
  dsimp only [t182727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199916_ok,t199917_ok,t199918_ok]
  decide +kernel
def t182726 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t182726_ok : checkTreeNode 12 85 13 [3,1,10,9,0,5,0,7,0,6,2] [12] [] t182726 = true := by
  decide +kernel
def t152636 : CertTree := (.advance 5 7 t182771)
theorem t152636_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,5,11,9,8,2] [] [] t152636 = true := by
  dsimp only [t152636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182771_ok]
  decide +kernel
def t152635 : CertTree := (.conflictDup 3 5 8 10)
theorem t152635_ok : checkTreeNode 12 85 12 [3,1,0,6,11,7,5,0,9,8,2] [] [] t152635 = true := by
  decide +kernel
def t152634 : CertTree := (.conflictDup 2 4 8 10)
theorem t152634_ok : checkTreeNode 12 85 12 [3,1,11,6,0,7,5,0,9,8,2] [] [] t152634 = true := by
  decide +kernel
def t152633 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152633_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,5,0,9,8,2] [11] [] t152633 = true := by
  decide +kernel
def t152632 : CertTree := (.conflictDup 5 8 8 11)
theorem t152632_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,5,9,11,8,2] [] [] t152632 = true := by
  decide +kernel
def t152631 : CertTree := (.advance 5 7 t182770)
theorem t152631_ok : checkTreeNode 12 85 12 [3,1,0,6,11,7,5,9,0,8,2] [] [] t152631 = true := by
  dsimp only [t152631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182770_ok]
  decide +kernel
def t152630 : CertTree := (.conflictDup 0 4 5 8)
theorem t152630_ok : checkTreeNode 12 85 12 [3,1,11,6,0,7,5,9,0,8,2] [] [] t152630 = true := by
  decide +kernel
def t152629 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152629_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,5,9,0,8,2] [11] [] t152629 = true := by
  decide +kernel
def t152628 : CertTree := (.conflictDup 4 7 8 11)
theorem t152628_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,5,0,11,8,2] [] [] t152628 = true := by
  decide +kernel
def t152627 : CertTree := (.conflictDup 4 6 6 8)
theorem t152627_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,5,11,0,8,2] [] [] t152627 = true := by
  decide +kernel
def t152626 : CertTree := (.conflictDup 1 3 5 7)
theorem t152626_ok : checkTreeNode 12 85 12 [3,1,11,6,9,7,5,0,0,8,2] [] [] t152626 = true := by
  decide +kernel
def t152625 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152625_ok : checkTreeNode 12 85 12 [3,1,0,6,9,7,5,0,0,8,2] [11] [] t152625 = true := by
  decide +kernel
def t152624 : CertTree := (.branch false t182767 [(2,t182768),(5,t182769)])
theorem t152624_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,5,11,9,8,2] [] [] t152624 = true := by
  dsimp only [t152624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182767_ok,t182768_ok,t182769_ok]
  decide +kernel
def t152623 : CertTree := (.branch false t182764 [(2,t182765),(7,t182766)])
theorem t152623_ok : checkTreeNode 12 85 12 [3,1,0,6,7,11,5,0,9,8,2] [] [] t152623 = true := by
  dsimp only [t152623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182764_ok,t182765_ok,t182766_ok]
  decide +kernel
def t152622 : CertTree := (.conflictDup 2 4 8 10)
theorem t152622_ok : checkTreeNode 12 85 12 [3,1,11,6,7,0,5,0,9,8,2] [] [] t152622 = true := by
  decide +kernel
def t152621 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t152621_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,5,0,9,8,2] [11] [] t152621 = true := by
  decide +kernel
def t152620 : CertTree := (.dual 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t152620_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,5,9,11,8,2] [] [] t152620 = true := by
  decide +kernel
def t152619 : CertTree := (.branch false t182761 [(2,t182762),(8,t182763)])
theorem t152619_ok : checkTreeNode 12 85 12 [3,1,0,6,7,11,5,9,0,8,2] [] [] t152619 = true := by
  dsimp only [t152619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182761_ok,t182762_ok,t182763_ok]
  decide +kernel
def t152618 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t152618_ok : checkTreeNode 12 85 12 [3,1,11,6,7,0,5,9,0,8,2] [] [] t152618 = true := by
  decide +kernel
def t152617 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t152617_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,5,9,0,8,2] [11] [] t152617 = true := by
  decide +kernel
def t152616 : CertTree := (.conflictDup 4 7 8 11)
theorem t152616_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,5,0,11,8,2] [] [] t152616 = true := by
  decide +kernel
def t152615 : CertTree := (.conflictDup 4 6 6 8)
theorem t152615_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,5,11,0,8,2] [] [] t152615 = true := by
  decide +kernel
def t152614 : CertTree := (.conflictDup 0 4 4 7)
theorem t152614_ok : checkTreeNode 12 85 12 [3,1,11,6,7,9,5,0,0,8,2] [] [] t152614 = true := by
  decide +kernel
def t152613 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152613_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,5,0,0,8,2] [11] [] t152613 = true := by
  decide +kernel
def t152612 : CertTree := (.conflictDup 4 6 6 8)
theorem t152612_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,5,11,8,10,2] [] [] t152612 = true := by
  decide +kernel
def t152611 : CertTree := (.conflictDup 1 3 9 11)
theorem t152611_ok : checkTreeNode 12 85 12 [3,1,11,6,7,9,5,0,8,10,2] [] [] t152611 = true := by
  decide +kernel
def t152610 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t152610_ok : checkTreeNode 12 85 12 [3,1,0,6,7,9,5,0,8,10,2] [11] [] t152610 = true := by
  decide +kernel
def t152609 : CertTree := (.conflictDup 5 7 7 9)
theorem t152609_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,11,9,7,6,2] [] [] t152609 = true := by
  decide +kernel
def t152608 : CertTree := (.conflictDup 4 6 7 9)
theorem t152608_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,0,9,7,6,2] [] [] t152608 = true := by
  decide +kernel
def t152607 : CertTree := (.conflictDup 0 3 8 11)
theorem t152607_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,0,9,7,6,2] [] [] t152607 = true := by
  decide +kernel
def t152606 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152606_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,0,9,7,6,2] [11] [] t152606 = true := by
  decide +kernel
def t152605 : CertTree := (.conflictDup 4 7 7 11)
theorem t152605_ok : checkTreeNode 12 85 12 [3,1,0,0,11,5,9,10,7,6,2] [] [] t152605 = true := by
  decide +kernel
def t152604 : CertTree := (.branch false t182758 [(2,t182759),(4,t182760)])
theorem t152604_ok : checkTreeNode 12 85 12 [3,1,0,11,0,5,9,10,7,6,2] [] [] t152604 = true := by
  dsimp only [t152604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182758_ok,t182759_ok,t182760_ok]
  decide +kernel
def t152603 : CertTree := (.conflictDup 0 3 8 11)
theorem t152603_ok : checkTreeNode 12 85 12 [3,1,11,0,0,5,9,10,7,6,2] [] [] t152603 = true := by
  decide +kernel
def t152602 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t152602_ok : checkTreeNode 12 85 12 [3,1,0,0,0,5,9,10,7,6,2] [11] [] t152602 = true := by
  decide +kernel
def t152601 : CertTree := (.branch false t182755 [(2,t182756),(4,t182757)])
theorem t152601_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,9,11,7,6,2] [] [] t152601 = true := by
  dsimp only [t152601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182755_ok,t182756_ok,t182757_ok]
  decide +kernel
def t152600 : CertTree := (.branch false t182752 [(2,t182753),(7,t182754)])
theorem t152600_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,9,0,7,6,2] [] [] t152600 = true := by
  dsimp only [t152600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182752_ok,t182753_ok,t182754_ok]
  decide +kernel
def t152599 : CertTree := (.conflictDup 0 3 8 11)
theorem t152599_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,9,0,7,6,2] [] [] t152599 = true := by
  decide +kernel
def t152598 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152598_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,9,0,7,6,2] [11] [] t152598 = true := by
  decide +kernel
def t152597 : CertTree := (.conflictDup 4 7 7 11)
theorem t152597_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,11,10,7,6,2] [] [] t152597 = true := by
  decide +kernel
def t152596 : CertTree := (.conflictDup 3 6 7 11)
theorem t152596_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,0,10,7,6,2] [] [] t152596 = true := by
  decide +kernel
def t152595 : CertTree := (.conflictDup 0 3 8 11)
theorem t152595_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,0,10,7,6,2] [] [] t152595 = true := by
  decide +kernel
def t152594 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152594_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,0,10,7,6,2] [11] [] t152594 = true := by
  decide +kernel
def t152593 : CertTree := (.conflictDup 3 6 7 10)
theorem t152593_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,0,11,7,6,2] [] [] t152593 = true := by
  decide +kernel
def t152592 : CertTree := (.branch false t182749 [(2,t182750),(7,t182751)])
theorem t152592_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,11,0,7,6,2] [] [] t152592 = true := by
  dsimp only [t152592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182749_ok,t182750_ok,t182751_ok]
  decide +kernel
def t152591 : CertTree := (.conflictDup 0 3 8 11)
theorem t152591_ok : checkTreeNode 12 85 12 [3,1,11,10,9,5,0,0,7,6,2] [] [] t152591 = true := by
  decide +kernel
def t152590 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t152590_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,0,0,7,6,2] [11] [] t152590 = true := by
  decide +kernel
def t152589 : CertTree := (.branch false t182746 [(2,t182747),(4,t182748)])
theorem t152589_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,11,10,7,6,2] [] [] t152589 = true := by
  dsimp only [t152589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182746_ok,t182747_ok,t182748_ok]
  decide +kernel
def t152588 : CertTree := (.conflictDup 3 6 7 11)
theorem t152588_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,0,10,7,6,2] [] [] t152588 = true := by
  decide +kernel
def t152587 : CertTree := (.conflictDup 0 3 8 11)
theorem t152587_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,0,10,7,6,2] [] [] t152587 = true := by
  decide +kernel
def t152586 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152586_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,0,10,7,6,2] [11] [] t152586 = true := by
  decide +kernel
def t152585 : CertTree := (.conflictDup 5 7 7 9)
theorem t152585_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,11,7,9,6,2] [] [] t152585 = true := by
  decide +kernel
def t152584 : CertTree := (.conflictDup 4 6 7 9)
theorem t152584_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,0,7,9,6,2] [] [] t152584 = true := by
  decide +kernel
def t152583 : CertTree := (.conflictDup 0 3 8 10)
theorem t152583_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,0,7,9,6,2] [] [] t152583 = true := by
  decide +kernel
def t152582 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152582_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,0,7,9,6,2] [11] [] t152582 = true := by
  decide +kernel
def t152581 : CertTree := (.conflictDup 4 7 7 10)
theorem t152581_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,9,7,11,6,2] [] [] t152581 = true := by
  decide +kernel
def t152580 : CertTree := (.conflictDup 3 5 5 8)
theorem t152580_ok : checkTreeNode 12 85 12 [3,1,0,11,10,5,9,7,0,6,2] [] [] t152580 = true := by
  decide +kernel
def t152579 : CertTree := (.conflictDup 0 3 4 6)
theorem t152579_ok : checkTreeNode 12 85 12 [3,1,11,0,10,5,9,7,0,6,2] [] [] t152579 = true := by
  decide +kernel
def t152578 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152578_ok : checkTreeNode 12 85 12 [3,1,0,0,10,5,9,7,0,6,2] [11] [] t152578 = true := by
  decide +kernel
def t152577 : CertTree := (.branch false t182743 [(2,t182744),(4,t182745)])
theorem t152577_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,9,7,11,6,2] [] [] t152577 = true := by
  dsimp only [t152577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182743_ok,t182744_ok,t182745_ok]
  decide +kernel
def t152576 : CertTree := (.conflictDup 4 6 6 8)
theorem t152576_ok : checkTreeNode 12 85 12 [3,1,0,10,11,5,9,7,0,6,2] [] [] t152576 = true := by
  decide +kernel
def t152575 : CertTree := (.conflictDup 2 4 5 8)
theorem t152575_ok : checkTreeNode 12 85 12 [3,1,11,10,0,5,9,7,0,6,2] [] [] t152575 = true := by
  decide +kernel
def t152574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152574_ok : checkTreeNode 12 85 12 [3,1,0,10,0,5,9,7,0,6,2] [11] [] t152574 = true := by
  decide +kernel
def t152573 : CertTree := (.conflictDup 6 8 8 11)
theorem t152573_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,11,7,10,6,2] [] [] t152573 = true := by
  decide +kernel
def t152572 : CertTree := (.conflictDup 3 6 7 11)
theorem t152572_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,0,7,10,6,2] [] [] t152572 = true := by
  decide +kernel
def t152571 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t152571_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,0,7,10,6,2] [] [] t152571 = true := by
  decide +kernel
def t152570 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t152570_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,0,7,10,6,2] [11] [] t152570 = true := by
  decide +kernel
def t152569 : CertTree := (.conflictDup 6 8 8 10)
theorem t152569_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,10,7,11,6,2] [] [] t152569 = true := by
  decide +kernel
def t152568 : CertTree := (.branch false t182740 [(2,t182741),(8,t182742)])
theorem t152568_ok : checkTreeNode 12 85 12 [3,1,0,11,9,5,10,7,0,6,2] [] [] t152568 = true := by
  dsimp only [t152568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182740_ok,t182741_ok,t182742_ok]
  decide +kernel
def t152567 : CertTree := (.conflictDup 0 3 5 7)
theorem t152567_ok : checkTreeNode 12 85 12 [3,1,11,0,9,5,10,7,0,6,2] [] [] t152567 = true := by
  decide +kernel
def t152566 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t152566_ok : checkTreeNode 12 85 12 [3,1,0,0,9,5,10,7,0,6,2] [11] [] t152566 = true := by
  decide +kernel
def t152565 : CertTree := (.conflictDup 3 5 8 11)
theorem t152565_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,0,7,11,6,2] [] [] t152565 = true := by
  decide +kernel
def t152564 : CertTree := (.branch false t182737 [(2,t182738),(8,t182739)])
theorem t152564_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,11,7,0,6,2] [] [] t152564 = true := by
  dsimp only [t152564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182737_ok,t182738_ok,t182739_ok]
  decide +kernel
def t152563 : CertTree := (.advance 1 3 t182736)
theorem t152563_ok : checkTreeNode 12 85 12 [3,1,11,10,9,5,0,7,0,6,2] [] [] t152563 = true := by
  dsimp only [t152563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182736_ok]
  decide +kernel
def t152562 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152562_ok : checkTreeNode 12 85 12 [3,1,0,10,9,5,0,7,0,6,2] [11] [] t152562 = true := by
  decide +kernel
def t152561 : CertTree := (.conflictDup 6 8 8 11)
theorem t152561_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,11,7,10,6,2] [] [] t152561 = true := by
  decide +kernel
def t152560 : CertTree := (.conflictDup 4 6 8 10)
theorem t152560_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,0,7,10,6,2] [] [] t152560 = true := by
  decide +kernel
def t152559 : CertTree := (.dual 5 [(1,p 0x1120e61e3148)] [])
theorem t152559_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,0,7,10,6,2] [] [] t152559 = true := by
  decide +kernel
def t152558 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152558_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,0,7,10,6,2] [11] [] t152558 = true := by
  decide +kernel
def t152557 : CertTree := (.conflictDup 6 8 8 10)
theorem t152557_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,10,7,11,6,2] [] [] t152557 = true := by
  decide +kernel
def t152556 : CertTree := (.branch false t182733 [(2,t182734),(8,t182735)])
theorem t152556_ok : checkTreeNode 12 85 12 [3,1,0,9,11,5,10,7,0,6,2] [] [] t152556 = true := by
  dsimp only [t152556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182733_ok,t182734_ok,t182735_ok]
  decide +kernel
def t152555 : CertTree := (.conflictDup 0 3 5 7)
theorem t152555_ok : checkTreeNode 12 85 12 [3,1,11,9,0,5,10,7,0,6,2] [] [] t152555 = true := by
  decide +kernel
def t152554 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152554_ok : checkTreeNode 12 85 12 [3,1,0,9,0,5,10,7,0,6,2] [11] [] t152554 = true := by
  decide +kernel
def t152553 : CertTree := (.conflictDup 3 5 8 11)
theorem t152553_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,0,7,11,6,2] [] [] t152553 = true := by
  decide +kernel
def t152552 : CertTree := (.branch false t182730 [(2,t182731),(8,t182732)])
theorem t152552_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,11,7,0,6,2] [] [] t152552 = true := by
  dsimp only [t152552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182730_ok,t182731_ok,t182732_ok]
  decide +kernel
def t152551 : CertTree := (.conflictDup 0 3 4 6)
theorem t152551_ok : checkTreeNode 12 85 12 [3,1,11,9,10,5,0,7,0,6,2] [] [] t152551 = true := by
  decide +kernel
def t152550 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152550_ok : checkTreeNode 12 85 12 [3,1,0,9,10,5,0,7,0,6,2] [11] [] t152550 = true := by
  decide +kernel
def t152549 : CertTree := (.branch false t182726 [(4,t182727),(6,t182728),(8,t182729)])
theorem t152549_ok : checkTreeNode 12 85 12 [3,1,10,9,0,5,0,7,0,6,2] [] [] t152549 = true := by
  dsimp only [t152549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182726_ok,t182727_ok,t182728_ok,t182729_ok]
  decide +kernel
def t112974 : CertTree := (.branch false t152633 [(2,t152634),(4,t152635),(7,t152636)])
theorem t112974_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,5,0,9,8,2] [] [] t112974 = true := by
  dsimp only [t112974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152633_ok,t152634_ok,t152635_ok,t152636_ok]
  decide +kernel
def t112973 : CertTree := (.branch false t152629 [(2,t152630),(4,t152631),(8,t152632)])
theorem t112973_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,5,9,0,8,2] [] [] t112973 = true := by
  dsimp only [t112973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152629_ok,t152630_ok,t152631_ok,t152632_ok]
  decide +kernel
def t112972 : CertTree := (.branch false t152625 [(2,t152626),(7,t152627),(8,t152628)])
theorem t112972_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,5,0,0,8,2] [] [] t112972 = true := by
  dsimp only [t112972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152625_ok,t152626_ok,t152627_ok,t152628_ok]
  decide +kernel
def t112971 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t112971_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,5,10,8,9,2] [] [] t112971 = true := by
  decide +kernel
def t112970 : CertTree := (.conflictDup 4 6 8 10)
theorem t112970_ok : checkTreeNode 12 85 11 [3,1,0,6,10,7,5,0,8,9,2] [] [] t112970 = true := by
  decide +kernel
def t112969 : CertTree := (.conflictDup 1 3 9 11)
theorem t112969_ok : checkTreeNode 12 85 11 [3,1,10,6,0,7,5,0,8,9,2] [] [] t112969 = true := by
  decide +kernel
def t112968 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112968_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,5,0,8,9,2] [10] [] t112968 = true := by
  decide +kernel
def t112967 : CertTree := (.conflictDup 5 7 9 11)
theorem t112967_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,5,0,8,10,2] [] [] t112967 = true := by
  decide +kernel
def t112966 : CertTree := (.conflictDup 3 5 6 8)
theorem t112966_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,5,10,8,0,2] [] [] t112966 = true := by
  decide +kernel
def t112965 : CertTree := (.conflictDup 2 4 4 6)
theorem t112965_ok : checkTreeNode 12 85 11 [3,1,10,6,9,7,5,0,8,0,2] [] [] t112965 = true := by
  decide +kernel
def t112964 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112964_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,5,0,8,0,2] [10] [] t112964 = true := by
  decide +kernel
def t112963 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t112963_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,5,8,10,9,2] [] [] t112963 = true := by
  decide +kernel
def t112962 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t112962_ok : checkTreeNode 12 85 11 [3,1,0,6,10,7,5,8,0,9,2] [] [] t112962 = true := by
  decide +kernel
def t112961 : CertTree := (.conflictDup 1 3 9 11)
theorem t112961_ok : checkTreeNode 12 85 11 [3,1,10,6,0,7,5,8,0,9,2] [] [] t112961 = true := by
  decide +kernel
def t112960 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t112960_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,5,8,0,9,2] [10] [] t112960 = true := by
  decide +kernel
def t112959 : CertTree := (.conflictDup 3 6 8 11)
theorem t112959_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,5,0,10,9,2] [] [] t112959 = true := by
  decide +kernel
def t112958 : CertTree := (.conflictDup 4 6 6 8)
theorem t112958_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,5,10,0,9,2] [] [] t112958 = true := by
  decide +kernel
def t112957 : CertTree := (.conflictDup 1 3 9 11)
theorem t112957_ok : checkTreeNode 12 85 11 [3,1,10,6,8,7,5,0,0,9,2] [] [] t112957 = true := by
  decide +kernel
def t112956 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t112956_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,5,0,0,9,2] [10] [] t112956 = true := by
  decide +kernel
def t112955 : CertTree := (.conflictDup 5 7 9 11)
theorem t112955_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,5,0,9,10,2] [] [] t112955 = true := by
  decide +kernel
def t112954 : CertTree := (.conflictDup 4 6 6 8)
theorem t112954_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,5,10,9,0,2] [] [] t112954 = true := by
  decide +kernel
def t112953 : CertTree := (.conflictDup 0 4 4 7)
theorem t112953_ok : checkTreeNode 12 85 11 [3,1,10,6,8,7,5,0,9,0,2] [] [] t112953 = true := by
  decide +kernel
def t112952 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112952_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,5,0,9,0,2] [10] [] t112952 = true := by
  decide +kernel
def t112951 : CertTree := (.branch false t152621 [(2,t152622),(5,t152623),(7,t152624)])
theorem t112951_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,5,0,9,8,2] [] [] t112951 = true := by
  dsimp only [t112951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152621_ok,t152622_ok,t152623_ok,t152624_ok]
  decide +kernel
def t112950 : CertTree := (.branch false t152617 [(2,t152618),(5,t152619),(8,t152620)])
theorem t112950_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,5,9,0,8,2] [] [] t112950 = true := by
  dsimp only [t112950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152617_ok,t152618_ok,t152619_ok,t152620_ok]
  decide +kernel
def t112949 : CertTree := (.branch false t152613 [(2,t152614),(7,t152615),(8,t152616)])
theorem t112949_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,5,0,0,8,2] [] [] t112949 = true := by
  dsimp only [t112949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152613_ok,t152614_ok,t152615_ok,t152616_ok]
  decide +kernel
def t112948 : CertTree := (.dual 9999 [(556,p 0x4c831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t112948_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,5,10,8,9,2] [] [] t112948 = true := by
  decide +kernel
def t112947 : CertTree := (.conflictDup 4 6 8 10)
theorem t112947_ok : checkTreeNode 12 85 11 [3,1,0,6,7,10,5,0,8,9,2] [] [] t112947 = true := by
  decide +kernel
def t112946 : CertTree := (.conflictDup 1 3 9 11)
theorem t112946_ok : checkTreeNode 12 85 11 [3,1,10,6,7,0,5,0,8,9,2] [] [] t112946 = true := by
  decide +kernel
def t112945 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t112945_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,5,0,8,9,2] [10] [] t112945 = true := by
  decide +kernel
def t112944 : CertTree := (.branch false t152610 [(2,t152611),(7,t152612)])
theorem t112944_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,5,0,8,10,2] [] [] t112944 = true := by
  dsimp only [t112944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152610_ok,t152611_ok,t152612_ok]
  decide +kernel
def t112943 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t112943_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,5,10,8,0,2] [] [] t112943 = true := by
  decide +kernel
def t112942 : CertTree := (.conflictDup 0 3 5 7)
theorem t112942_ok : checkTreeNode 12 85 11 [3,1,10,6,7,9,5,0,8,0,2] [] [] t112942 = true := by
  decide +kernel
def t112941 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112941_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,5,0,8,0,2] [10] [] t112941 = true := by
  decide +kernel
def t112940 : CertTree := (.conflictDup 5 7 8 11)
theorem t112940_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,10,9,7,6,2] [] [] t112940 = true := by
  decide +kernel
def t112939 : CertTree := (.conflictDup 4 6 8 11)
theorem t112939_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,0,9,7,6,2] [] [] t112939 = true := by
  decide +kernel
def t112938 : CertTree := (.branch false t152606 [(2,t152607),(4,t152608),(6,t152609)])
theorem t112938_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,0,9,7,6,2] [] [] t112938 = true := by
  dsimp only [t112938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152606_ok,t152607_ok,t152608_ok,t152609_ok]
  decide +kernel
def t112937 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t112937_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,0,9,7,6,2] [] [] t112937 = true := by
  decide +kernel
def t112936 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t112936_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,0,9,7,6,2] [10] [] t112936 = true := by
  decide +kernel
def t112935 : CertTree := (.branch false t152602 [(2,t152603),(3,t152604),(4,t152605)])
theorem t112935_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,9,10,7,6,2] [] [] t112935 = true := by
  dsimp only [t112935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152602_ok,t152603_ok,t152604_ok,t152605_ok]
  decide +kernel
def t112934 : CertTree := (.conflictDup 4 6 8 11)
theorem t112934_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,9,0,7,6,2] [] [] t112934 = true := by
  decide +kernel
def t112933 : CertTree := (.branch false t152598 [(2,t152599),(4,t152600),(7,t152601)])
theorem t112933_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,9,0,7,6,2] [] [] t112933 = true := by
  dsimp only [t112933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152598_ok,t152599_ok,t152600_ok,t152601_ok]
  decide +kernel
def t112932 : CertTree := (.conflictDup 0 3 5 7)
theorem t112932_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,9,0,7,6,2] [] [] t112932 = true := by
  decide +kernel
def t112931 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t112931_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,9,0,7,6,2] [10] [] t112931 = true := by
  decide +kernel
def t112930 : CertTree := (.branch false t152594 [(2,t152595),(3,t152596),(6,t152597)])
theorem t112930_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,10,7,6,2] [] [] t112930 = true := by
  dsimp only [t112930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152594_ok,t152595_ok,t152596_ok,t152597_ok]
  decide +kernel
def t112929 : CertTree := (.conflictDup 5 7 8 11)
theorem t112929_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,10,0,7,6,2] [] [] t112929 = true := by
  decide +kernel
def t112928 : CertTree := (.branch false t152590 [(2,t152591),(6,t152592),(7,t152593)])
theorem t112928_ok : checkTreeNode 12 85 11 [3,1,0,10,9,5,0,0,7,6,2] [] [] t112928 = true := by
  dsimp only [t112928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152590_ok,t152591_ok,t152592_ok,t152593_ok]
  decide +kernel
def t112927 : CertTree := (.conflictDup 0 3 4 6)
theorem t112927_ok : checkTreeNode 12 85 11 [3,1,10,0,9,5,0,0,7,6,2] [] [] t112927 = true := by
  decide +kernel
def t112926 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t112926_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,0,7,6,2] [10] [] t112926 = true := by
  decide +kernel
def t112925 : CertTree := (.branch false t152586 [(2,t152587),(4,t152588),(6,t152589)])
theorem t112925_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,10,7,6,2] [] [] t112925 = true := by
  dsimp only [t112925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152586_ok,t152587_ok,t152588_ok,t152589_ok]
  decide +kernel
def t112924 : CertTree := (.conflictDup 5 7 8 11)
theorem t112924_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,10,0,7,6,2] [] [] t112924 = true := by
  decide +kernel
def t112923 : CertTree := (.conflictDup 4 6 8 11)
theorem t112923_ok : checkTreeNode 12 85 11 [3,1,0,9,10,5,0,0,7,6,2] [] [] t112923 = true := by
  decide +kernel
def t112922 : CertTree := (.dual 2 [(1,p 0x133c7398314a)] [])
theorem t112922_ok : checkTreeNode 12 85 11 [3,1,10,9,0,5,0,0,7,6,2] [] [] t112922 = true := by
  decide +kernel
def t112921 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t112921_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,0,7,6,2] [10] [] t112921 = true := by
  decide +kernel
def t112920 : CertTree := (.conflictDup 6 8 8 11)
theorem t112920_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,10,7,9,6,2] [] [] t112920 = true := by
  decide +kernel
def t112919 : CertTree := (.conflictDup 4 6 8 10)
theorem t112919_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,0,7,9,6,2] [] [] t112919 = true := by
  decide +kernel
def t112918 : CertTree := (.branch false t152582 [(2,t152583),(4,t152584),(6,t152585)])
theorem t112918_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,0,7,9,6,2] [] [] t112918 = true := by
  dsimp only [t112918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152582_ok,t152583_ok,t152584_ok,t152585_ok]
  decide +kernel
def t112917 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t112917_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,0,7,9,6,2] [] [] t112917 = true := by
  decide +kernel
def t112916 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t112916_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,0,7,9,6,2] [10] [] t112916 = true := by
  decide +kernel
def t112915 : CertTree := (.conflictDup 6 8 8 10)
theorem t112915_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,9,7,10,6,2] [] [] t112915 = true := by
  decide +kernel
def t112914 : CertTree := (.branch false t152578 [(2,t152579),(3,t152580),(8,t152581)])
theorem t112914_ok : checkTreeNode 12 85 11 [3,1,0,0,10,5,9,7,0,6,2] [] [] t112914 = true := by
  dsimp only [t112914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152578_ok,t152579_ok,t152580_ok,t152581_ok]
  decide +kernel
def t112913 : CertTree := (.branch false t152574 [(2,t152575),(4,t152576),(8,t152577)])
theorem t112913_ok : checkTreeNode 12 85 11 [3,1,0,10,0,5,9,7,0,6,2] [] [] t112913 = true := by
  dsimp only [t112913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152574_ok,t152575_ok,t152576_ok,t152577_ok]
  decide +kernel
def t112912 : CertTree := (.conflictDup 0 3 5 7)
theorem t112912_ok : checkTreeNode 12 85 11 [3,1,10,0,0,5,9,7,0,6,2] [] [] t112912 = true := by
  decide +kernel
def t112911 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t112911_ok : checkTreeNode 12 85 11 [3,1,0,0,0,5,9,7,0,6,2] [10] [] t112911 = true := by
  decide +kernel
def t112910 : CertTree := (.branch false t152570 [(2,t152571),(3,t152572),(6,t152573)])
theorem t112910_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,7,10,6,2] [] [] t112910 = true := by
  dsimp only [t112910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152570_ok,t152571_ok,t152572_ok,t152573_ok]
  decide +kernel
def t112909 : CertTree := (.branch false t152566 [(2,t152567),(3,t152568),(8,t152569)])
theorem t112909_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,10,7,0,6,2] [] [] t112909 = true := by
  dsimp only [t112909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152566_ok,t152567_ok,t152568_ok,t152569_ok]
  decide +kernel
def t112908 : CertTree := (.branch false t152562 [(2,t152563),(6,t152564),(8,t152565)])
theorem t112908_ok : checkTreeNode 12 85 11 [3,1,0,10,9,5,0,7,0,6,2] [] [] t112908 = true := by
  dsimp only [t112908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152562_ok,t152563_ok,t152564_ok,t152565_ok]
  decide +kernel
def t112907 : CertTree := (.conflictDup 0 3 4 6)
theorem t112907_ok : checkTreeNode 12 85 11 [3,1,10,0,9,5,0,7,0,6,2] [] [] t112907 = true := by
  decide +kernel
def t112906 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112906_ok : checkTreeNode 12 85 11 [3,1,0,0,9,5,0,7,0,6,2] [10] [] t112906 = true := by
  decide +kernel
def t112905 : CertTree := (.branch false t152558 [(2,t152559),(4,t152560),(6,t152561)])
theorem t112905_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,7,10,6,2] [] [] t112905 = true := by
  dsimp only [t112905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152558_ok,t152559_ok,t152560_ok,t152561_ok]
  decide +kernel
def t112904 : CertTree := (.branch false t152554 [(2,t152555),(4,t152556),(8,t152557)])
theorem t112904_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,10,7,0,6,2] [] [] t112904 = true := by
  dsimp only [t112904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152554_ok,t152555_ok,t152556_ok,t152557_ok]
  decide +kernel
def t112903 : CertTree := (.branch false t152550 [(2,t152551),(6,t152552),(8,t152553)])
theorem t112903_ok : checkTreeNode 12 85 11 [3,1,0,9,10,5,0,7,0,6,2] [] [] t112903 = true := by
  dsimp only [t112903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152550_ok,t152551_ok,t152552_ok,t152553_ok]
  decide +kernel
def t112902 : CertTree := (.advance 1 3 t152549)
theorem t112902_ok : checkTreeNode 12 85 11 [3,1,10,9,0,5,0,7,0,6,2] [] [] t112902 = true := by
  dsimp only [t112902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152549_ok]
  decide +kernel
def t112901 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112901_ok : checkTreeNode 12 85 11 [3,1,0,9,0,5,0,7,0,6,2] [10] [] t112901 = true := by
  decide +kernel
def t74253 : CertTree := (.advance 9 11 t112974)
theorem t74253_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,0,9,8,2] [] [] t74253 = true := by
  dsimp only [t74253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112974_ok]
  decide +kernel
def t74252 : CertTree := (.advance 9 11 t112973)
theorem t74252_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,9,0,8,2] [] [] t74252 = true := by
  dsimp only [t74252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112973_ok]
  decide +kernel
def t74251 : CertTree := (.advance 9 11 t112972)
theorem t74251_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,5,0,0,8,2] [] [] t74251 = true := by
  dsimp only [t74251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112972_ok]
  decide +kernel
def t74250 : CertTree := (.conflictDup 1 3 9 11)
theorem t74250_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,5,0,0,8,2] [] [] t74250 = true := by
  decide +kernel
def t74249 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t74249_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,0,0,8,2] [9] [] t74249 = true := by
  decide +kernel
def t74248 : CertTree := (.branch false t112968 [(2,t112969),(4,t112970),(7,t112971)])
theorem t74248_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,0,8,9,2] [] [] t74248 = true := by
  dsimp only [t74248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112968_ok,t112969_ok,t112970_ok,t112971_ok]
  decide +kernel
def t74247 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74247_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,9,8,0,2] [] [] t74247 = true := by
  decide +kernel
def t74246 : CertTree := (.branch false t112964 [(2,t112965),(7,t112966),(9,t112967)])
theorem t74246_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,5,0,8,0,2] [] [] t74246 = true := by
  dsimp only [t74246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112964_ok,t112965_ok,t112966_ok,t112967_ok]
  decide +kernel
def t74245 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74245_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,5,0,8,0,2] [] [] t74245 = true := by
  decide +kernel
def t74244 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74244_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,0,8,0,2] [9] [] t74244 = true := by
  decide +kernel
def t74243 : CertTree := (.branch false t112960 [(2,t112961),(4,t112962),(8,t112963)])
theorem t74243_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,8,0,9,2] [] [] t74243 = true := by
  dsimp only [t74243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112960_ok,t112961_ok,t112962_ok,t112963_ok]
  decide +kernel
def t74242 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74242_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,8,9,0,2] [] [] t74242 = true := by
  decide +kernel
def t74241 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74241_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,5,8,0,0,2] [] [] t74241 = true := by
  decide +kernel
def t74240 : CertTree := (.conflictDup 0 3 6 8)
theorem t74240_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,5,8,0,0,2] [] [] t74240 = true := by
  decide +kernel
def t74239 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74239_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,5,8,0,0,2] [9] [] t74239 = true := by
  decide +kernel
def t74238 : CertTree := (.branch false t112956 [(2,t112957),(7,t112958),(8,t112959)])
theorem t74238_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,5,0,0,9,2] [] [] t74238 = true := by
  dsimp only [t74238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112956_ok,t112957_ok,t112958_ok,t112959_ok]
  decide +kernel
def t74237 : CertTree := (.branch false t112952 [(2,t112953),(7,t112954),(9,t112955)])
theorem t74237_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,5,0,9,0,2] [] [] t74237 = true := by
  dsimp only [t74237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112952_ok,t112953_ok,t112954_ok,t112955_ok]
  decide +kernel
def t74236 : CertTree := (.conflictDup 3 5 6 8)
theorem t74236_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,5,9,0,0,2] [] [] t74236 = true := by
  decide +kernel
def t74235 : CertTree := (.conflictDup 2 4 4 6)
theorem t74235_ok : checkTreeNode 12 85 10 [3,1,9,6,8,7,5,0,0,0,2] [] [] t74235 = true := by
  decide +kernel
def t74234 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t74234_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,5,0,0,0,2] [9] [] t74234 = true := by
  decide +kernel
def t74233 : CertTree := (.advance 9 11 t112951)
theorem t74233_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,5,0,9,8,2] [] [] t74233 = true := by
  dsimp only [t74233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112951_ok]
  decide +kernel
def t74232 : CertTree := (.advance 9 11 t112950)
theorem t74232_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,5,9,0,8,2] [] [] t74232 = true := by
  dsimp only [t74232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112950_ok]
  decide +kernel
def t74231 : CertTree := (.advance 9 11 t112949)
theorem t74231_ok : checkTreeNode 12 85 10 [3,1,0,6,7,9,5,0,0,8,2] [] [] t74231 = true := by
  dsimp only [t74231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112949_ok]
  decide +kernel
def t74230 : CertTree := (.conflictDup 1 3 9 11)
theorem t74230_ok : checkTreeNode 12 85 10 [3,1,9,6,7,0,5,0,0,8,2] [] [] t74230 = true := by
  decide +kernel
def t74229 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t74229_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,5,0,0,8,2] [9] [] t74229 = true := by
  decide +kernel
def t74228 : CertTree := (.branch false t112945 [(2,t112946),(5,t112947),(7,t112948)])
theorem t74228_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,5,0,8,9,2] [] [] t74228 = true := by
  dsimp only [t74228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112945_ok,t112946_ok,t112947_ok,t112948_ok]
  decide +kernel
def t74227 : CertTree := (.dual 10000 [(741,p 0xb96a48b5205a8e4c831441882c518828c2),(370,p 0xb96a48b5205a8e44731439882c518828c2)] [])
theorem t74227_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,5,9,8,0,2] [] [] t74227 = true := by
  decide +kernel
def t74226 : CertTree := (.branch false t112941 [(2,t112942),(7,t112943),(9,t112944)])
theorem t74226_ok : checkTreeNode 12 85 10 [3,1,0,6,7,9,5,0,8,0,2] [] [] t74226 = true := by
  dsimp only [t74226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112941_ok,t112942_ok,t112943_ok,t112944_ok]
  decide +kernel
def t74225 : CertTree := (.conflictDup 0 3 3 5)
theorem t74225_ok : checkTreeNode 12 85 10 [3,1,9,6,7,0,5,0,8,0,2] [] [] t74225 = true := by
  decide +kernel
def t74224 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74224_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,5,0,8,0,2] [9] [] t74224 = true := by
  decide +kernel
def t74223 : CertTree := (.branch false t112936 [(2,t112937),(3,t112938),(4,t112939),(6,t112940)])
theorem t74223_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,9,7,6,2] [] [] t74223 = true := by
  dsimp only [t74223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112936_ok,t112937_ok,t112938_ok,t112939_ok,t112940_ok]
  decide +kernel
def t74222 : CertTree := (.branch false t112931 [(2,t112932),(3,t112933),(4,t112934),(7,t112935)])
theorem t74222_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,9,0,7,6,2] [] [] t74222 = true := by
  dsimp only [t74222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112931_ok,t112932_ok,t112933_ok,t112934_ok,t112935_ok]
  decide +kernel
def t74221 : CertTree := (.branch false t112926 [(2,t112927),(3,t112928),(6,t112929),(7,t112930)])
theorem t74221_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,0,0,7,6,2] [] [] t74221 = true := by
  dsimp only [t74221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112926_ok,t112927_ok,t112928_ok,t112929_ok,t112930_ok]
  decide +kernel
def t74220 : CertTree := (.branch false t112921 [(2,t112922),(4,t112923),(6,t112924),(7,t112925)])
theorem t74220_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,0,0,7,6,2] [] [] t74220 = true := by
  dsimp only [t74220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112921_ok,t112922_ok,t112923_ok,t112924_ok,t112925_ok]
  decide +kernel
def t74219 : CertTree := (.conflictDup 0 3 8 10)
theorem t74219_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,0,0,7,6,2] [] [] t74219 = true := by
  decide +kernel
def t74218 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t74218_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,0,7,6,2] [9] [] t74218 = true := by
  decide +kernel
def t74217 : CertTree := (.branch false t112916 [(2,t112917),(3,t112918),(4,t112919),(6,t112920)])
theorem t74217_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,7,9,6,2] [] [] t74217 = true := by
  dsimp only [t74217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112916_ok,t112917_ok,t112918_ok,t112919_ok,t112920_ok]
  decide +kernel
def t74216 : CertTree := (.branch false t112911 [(2,t112912),(3,t112913),(4,t112914),(8,t112915)])
theorem t74216_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,9,7,0,6,2] [] [] t74216 = true := by
  dsimp only [t74216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112911_ok,t112912_ok,t112913_ok,t112914_ok,t112915_ok]
  decide +kernel
def t74215 : CertTree := (.branch false t112906 [(2,t112907),(3,t112908),(6,t112909),(8,t112910)])
theorem t74215_ok : checkTreeNode 12 85 10 [3,1,0,0,9,5,0,7,0,6,2] [] [] t74215 = true := by
  dsimp only [t74215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112906_ok,t112907_ok,t112908_ok,t112909_ok,t112910_ok]
  decide +kernel
def t74214 : CertTree := (.branch false t112901 [(2,t112902),(4,t112903),(6,t112904),(8,t112905)])
theorem t74214_ok : checkTreeNode 12 85 10 [3,1,0,9,0,5,0,7,0,6,2] [] [] t74214 = true := by
  dsimp only [t74214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112901_ok,t112902_ok,t112903_ok,t112904_ok,t112905_ok]
  decide +kernel
def t74213 : CertTree := (.dual 1 [(1,p 0x4a521ce7162108)] [])
theorem t74213_ok : checkTreeNode 12 85 10 [3,1,9,0,0,5,0,7,0,6,2] [] [] t74213 = true := by
  decide +kernel
def t74212 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t74212_ok : checkTreeNode 12 85 10 [3,1,0,0,0,5,0,7,0,6,2] [9] [] t74212 = true := by
  decide +kernel
def t39969 : CertTree := (.branch false t74249 [(2,t74250),(4,t74251),(7,t74252),(8,t74253)])
theorem t39969_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,5,0,0,8,2] [] [] t39969 = true := by
  dsimp only [t39969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74249_ok,t74250_ok,t74251_ok,t74252_ok,t74253_ok]
  decide +kernel
def t39968 : CertTree := (.branch false t74244 [(2,t74245),(4,t74246),(7,t74247),(9,t74248)])
theorem t39968_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,5,0,8,0,2] [] [] t39968 = true := by
  dsimp only [t39968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74244_ok,t74245_ok,t74246_ok,t74247_ok,t74248_ok]
  decide +kernel
def t39967 : CertTree := (.branch false t74239 [(2,t74240),(4,t74241),(8,t74242),(9,t74243)])
theorem t39967_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,5,8,0,0,2] [] [] t39967 = true := by
  dsimp only [t39967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74239_ok,t74240_ok,t74241_ok,t74242_ok,t74243_ok]
  decide +kernel
def t39966 : CertTree := (.branch false t74234 [(2,t74235),(7,t74236),(8,t74237),(9,t74238)])
theorem t39966_ok : checkTreeNode 12 85 9 [3,1,0,6,8,7,5,0,0,0,2] [] [] t39966 = true := by
  dsimp only [t39966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74234_ok,t74235_ok,t74236_ok,t74237_ok,t74238_ok]
  decide +kernel
def t39965 : CertTree := (.conflictDup 0 3 5 7)
theorem t39965_ok : checkTreeNode 12 85 9 [3,1,8,6,0,7,5,0,0,0,2] [] [] t39965 = true := by
  decide +kernel
def t39964 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t39964_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,5,0,0,0,2] [8] [] t39964 = true := by
  decide +kernel
def t39963 : CertTree := (.branch false t74229 [(2,t74230),(5,t74231),(7,t74232),(8,t74233)])
theorem t39963_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,5,0,0,8,2] [] [] t39963 = true := by
  dsimp only [t39963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74229_ok,t74230_ok,t74231_ok,t74232_ok,t74233_ok]
  decide +kernel
def t39962 : CertTree := (.branch false t74224 [(2,t74225),(5,t74226),(7,t74227),(9,t74228)])
theorem t39962_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,5,0,8,0,2] [] [] t39962 = true := by
  dsimp only [t39962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74224_ok,t74225_ok,t74226_ok,t74227_ok,t74228_ok]
  decide +kernel
def t39961 : CertTree := (.conflictDup 3 5 6 8)
theorem t39961_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,5,8,0,0,2] [] [] t39961 = true := by
  decide +kernel
def t39960 : CertTree := (.conflictDup 3 5 5 7)
theorem t39960_ok : checkTreeNode 12 85 9 [3,1,0,6,7,8,5,0,0,0,2] [] [] t39960 = true := by
  decide +kernel
def t39959 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t39959_ok : checkTreeNode 12 85 9 [3,1,8,6,7,0,5,0,0,0,2] [] [] t39959 = true := by
  decide +kernel
def t39958 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t39958_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,5,0,0,0,2] [8] [] t39958 = true := by
  decide +kernel
def t39957 : CertTree := (.branch false t74218 [(2,t74219),(3,t74220),(4,t74221),(6,t74222),(7,t74223)])
theorem t39957_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,0,7,6,2] [] [] t39957 = true := by
  dsimp only [t39957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74218_ok,t74219_ok,t74220_ok,t74221_ok,t74222_ok,t74223_ok]
  decide +kernel
def t39956 : CertTree := (.branch false t74212 [(2,t74213),(3,t74214),(4,t74215),(6,t74216),(8,t74217)])
theorem t39956_ok : checkTreeNode 12 85 9 [3,1,0,0,0,5,0,7,0,6,2] [] [] t39956 = true := by
  dsimp only [t39956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74212_ok,t74213_ok,t74214_ok,t74215_ok,t74216_ok,t74217_ok]
  decide +kernel
def t19738 : CertTree := (.branch false t39964 [(2,t39965),(4,t39966),(7,t39967),(8,t39968),(9,t39969)])
theorem t19738_ok : checkTreeNode 12 85 8 [3,1,0,6,0,7,5,0,0,0,2] [] [] t19738 = true := by
  dsimp only [t19738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39964_ok,t39965_ok,t39966_ok,t39967_ok,t39968_ok,t39969_ok]
  decide +kernel
def t19737 : CertTree := (.branch false t39958 [(2,t39959),(5,t39960),(7,t39961),(8,t39962),(9,t39963)])
theorem t19737_ok : checkTreeNode 12 85 8 [3,1,0,6,7,0,5,0,0,0,2] [] [] t19737 = true := by
  dsimp only [t19737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39958_ok,t39959_ok,t39960_ok,t39961_ok,t39962_ok,t39963_ok]
  decide +kernel
def t19736 : CertTree := (.dual 2 [(1,p 0x5d344841c7962948)] [])
theorem t19736_ok : checkTreeNode 12 85 8 [3,1,7,6,0,0,5,0,0,0,2] [] [] t19736 = true := by
  decide +kernel
def t19735 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t19735_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,5,0,0,0,2] [7] [] t19735 = true := by
  decide +kernel
def t19734 : CertTree := (.advance 9 11 t39957)
theorem t19734_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,0,7,6,2] [] [] t19734 = true := by
  dsimp only [t19734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39957_ok]
  decide +kernel
def t19733 : CertTree := (.advance 9 11 t39956)
theorem t19733_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,7,0,6,2] [] [] t19733 = true := by
  dsimp only [t19733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39956_ok]
  decide +kernel
end Pure12L85
