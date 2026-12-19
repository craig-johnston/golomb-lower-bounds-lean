import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208372 : CertTree := (.conflictDup 2 5 7 10)
theorem t208372_ok : checkTreeNode 12 85 16 [1,5,15,2,10,8,11,14,9,4,3] [] [] t208372 = true := by
  decide +kernel
def t208371 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208371_ok : checkTreeNode 12 85 16 [1,5,0,2,10,8,11,14,9,4,3] [15] [] t208371 = true := by
  decide +kernel
def t202061 : CertTree := (.conflictDup 4 6 7 10)
theorem t202061_ok : checkTreeNode 12 85 15 [1,5,0,2,10,14,8,11,9,4,3] [] [] t202061 = true := by
  decide +kernel
def t202060 : CertTree := (.conflictDup 2 4 8 11)
theorem t202060_ok : checkTreeNode 12 85 15 [1,5,14,2,10,0,8,11,9,4,3] [] [] t202060 = true := by
  decide +kernel
def t202059 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t202059_ok : checkTreeNode 12 85 15 [1,5,0,2,10,0,8,11,9,4,3] [14] [] t202059 = true := by
  decide +kernel
def t202058 : CertTree := (.conflictDup 3 6 7 9)
theorem t202058_ok : checkTreeNode 12 85 15 [1,5,0,2,10,11,8,14,9,4,3] [] [] t202058 = true := by
  decide +kernel
def t202057 : CertTree := (.conflictDup 2 4 8 11)
theorem t202057_ok : checkTreeNode 12 85 15 [1,5,14,2,10,11,8,0,9,4,3] [] [] t202057 = true := by
  decide +kernel
def t202056 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202056_ok : checkTreeNode 12 85 15 [1,5,0,2,10,11,8,0,9,4,3] [14] [] t202056 = true := by
  decide +kernel
def t202055 : CertTree := (.conflictDup 0 3 7 9)
theorem t202055_ok : checkTreeNode 12 85 15 [1,5,14,2,10,13,8,9,11,4,3] [] [] t202055 = true := by
  decide +kernel
def t202054 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t202054_ok : checkTreeNode 12 85 15 [1,5,0,2,10,13,8,9,11,4,3] [14] [] t202054 = true := by
  decide +kernel
def t202053 : CertTree := (.branch false t208371 [(2,t208372)])
theorem t202053_ok : checkTreeNode 12 85 15 [1,5,0,2,10,8,11,14,9,4,3] [] [] t202053 = true := by
  dsimp only [t202053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208371_ok,t208372_ok]
  decide +kernel
def t202052 : CertTree := (.conflictDup 2 4 8 11)
theorem t202052_ok : checkTreeNode 12 85 15 [1,5,14,2,10,8,11,0,9,4,3] [] [] t202052 = true := by
  decide +kernel
def t202051 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202051_ok : checkTreeNode 12 85 15 [1,5,0,2,10,8,11,0,9,4,3] [14] [] t202051 = true := by
  decide +kernel
def t187794 : CertTree := (.conflictDup 4 6 7 10)
theorem t187794_ok : checkTreeNode 12 85 14 [1,5,0,2,10,13,9,8,11,4,3] [] [] t187794 = true := by
  decide +kernel
def t187793 : CertTree := (.conflictDup 1 3 8 11)
theorem t187793_ok : checkTreeNode 12 85 14 [1,5,13,2,10,0,9,8,11,4,3] [] [] t187793 = true := by
  decide +kernel
def t187792 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187792_ok : checkTreeNode 12 85 14 [1,5,0,2,10,0,9,8,11,4,3] [13] [] t187792 = true := by
  decide +kernel
def t187791 : CertTree := (.conflictDup 5 7 8 11)
theorem t187791_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,9,8,13,4,3] [] [] t187791 = true := by
  decide +kernel
def t187790 : CertTree := (.conflictDup 1 4 5 7)
theorem t187790_ok : checkTreeNode 12 85 14 [1,5,13,2,10,11,9,8,0,4,3] [] [] t187790 = true := by
  decide +kernel
def t187789 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187789_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,9,8,0,4,3] [13] [] t187789 = true := by
  decide +kernel
def t187788 : CertTree := (.conflictDup 5 7 7 11)
theorem t187788_ok : checkTreeNode 12 85 14 [1,5,0,2,9,13,12,8,10,4,3] [] [] t187788 = true := by
  decide +kernel
def t187787 : CertTree := (.conflictDup 1 3 7 9)
theorem t187787_ok : checkTreeNode 12 85 14 [1,5,13,2,9,0,12,8,10,4,3] [] [] t187787 = true := by
  decide +kernel
def t187786 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187786_ok : checkTreeNode 12 85 14 [1,5,0,2,9,0,12,8,10,4,3] [13] [] t187786 = true := by
  decide +kernel
def t187785 : CertTree := (.conflictDup 5 7 7 11)
theorem t187785_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,13,8,10,4,3] [] [] t187785 = true := by
  decide +kernel
def t187784 : CertTree := (.conflictDup 1 3 7 9)
theorem t187784_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,0,8,10,4,3] [] [] t187784 = true := by
  decide +kernel
def t187783 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187783_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,0,8,10,4,3] [13] [] t187783 = true := by
  decide +kernel
def t187782 : CertTree := (.conflictDup 3 6 7 10)
theorem t187782_ok : checkTreeNode 12 85 14 [1,5,0,2,9,13,10,8,12,4,3] [] [] t187782 = true := by
  decide +kernel
def t187781 : CertTree := (.conflictDup 0 3 8 11)
theorem t187781_ok : checkTreeNode 12 85 14 [1,5,13,2,9,0,10,8,12,4,3] [] [] t187781 = true := by
  decide +kernel
def t187780 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187780_ok : checkTreeNode 12 85 14 [1,5,0,2,9,0,10,8,12,4,3] [13] [] t187780 = true := by
  decide +kernel
def t187779 : CertTree := (.conflictDup 4 6 7 9)
theorem t187779_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,10,8,13,4,3] [] [] t187779 = true := by
  decide +kernel
def t187778 : CertTree := (.conflictDup 1 3 6 8)
theorem t187778_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,10,8,0,4,3] [] [] t187778 = true := by
  decide +kernel
def t187777 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187777_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,10,8,0,4,3] [13] [] t187777 = true := by
  decide +kernel
def t187776 : CertTree := (.conflictDup 6 8 8 11)
theorem t187776_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,12,8,13,4,3] [] [] t187776 = true := by
  decide +kernel
def t187775 : CertTree := (.conflictDup 1 4 6 8)
theorem t187775_ok : checkTreeNode 12 85 14 [1,5,13,2,9,10,12,8,0,4,3] [] [] t187775 = true := by
  decide +kernel
def t187774 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187774_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,12,8,0,4,3] [13] [] t187774 = true := by
  decide +kernel
def t187773 : CertTree := (.branch false t202059 [(2,t202060),(5,t202061)])
theorem t187773_ok : checkTreeNode 12 85 14 [1,5,0,2,10,0,8,11,9,4,3] [] [] t187773 = true := by
  dsimp only [t187773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202059_ok,t202060_ok,t202061_ok]
  decide +kernel
def t187772 : CertTree := (.branch false t202056 [(2,t202057),(7,t202058)])
theorem t187772_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,8,0,9,4,3] [] [] t187772 = true := by
  dsimp only [t187772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202056_ok,t202057_ok,t202058_ok]
  decide +kernel
def t187771 : CertTree := (.branch false t202054 [(2,t202055)])
theorem t187771_ok : checkTreeNode 12 85 14 [1,5,0,2,10,13,8,9,11,4,3] [] [] t187771 = true := by
  dsimp only [t187771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202054_ok,t202055_ok]
  decide +kernel
def t187770 : CertTree := (.conflictDup 1 3 8 11)
theorem t187770_ok : checkTreeNode 12 85 14 [1,5,13,2,10,0,8,9,11,4,3] [] [] t187770 = true := by
  decide +kernel
def t187769 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187769_ok : checkTreeNode 12 85 14 [1,5,0,2,10,0,8,9,11,4,3] [13] [] t187769 = true := by
  decide +kernel
def t187768 : CertTree := (.conflictDup 6 8 8 10)
theorem t187768_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,8,9,13,4,3] [] [] t187768 = true := by
  decide +kernel
def t187767 : CertTree := (.conflictDup 0 3 5 7)
theorem t187767_ok : checkTreeNode 12 85 14 [1,5,13,2,10,11,8,9,0,4,3] [] [] t187767 = true := by
  decide +kernel
def t187766 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187766_ok : checkTreeNode 12 85 14 [1,5,0,2,10,11,8,9,0,4,3] [13] [] t187766 = true := by
  decide +kernel
def t187765 : CertTree := (.conflictDup 3 6 6 8)
theorem t187765_ok : checkTreeNode 12 85 14 [1,5,0,2,10,9,8,13,11,4,3] [] [] t187765 = true := by
  decide +kernel
def t187764 : CertTree := (.conflictDup 1 3 8 11)
theorem t187764_ok : checkTreeNode 12 85 14 [1,5,13,2,10,9,8,0,11,4,3] [] [] t187764 = true := by
  decide +kernel
def t187763 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187763_ok : checkTreeNode 12 85 14 [1,5,0,2,10,9,8,0,11,4,3] [13] [] t187763 = true := by
  decide +kernel
def t187762 : CertTree := (.conflictDup 4 6 7 9)
theorem t187762_ok : checkTreeNode 12 85 14 [1,5,0,2,9,13,8,12,10,4,3] [] [] t187762 = true := by
  decide +kernel
def t187761 : CertTree := (.conflictDup 1 5 7 11)
theorem t187761_ok : checkTreeNode 12 85 14 [1,5,13,2,9,0,8,12,10,4,3] [] [] t187761 = true := by
  decide +kernel
def t187760 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187760_ok : checkTreeNode 12 85 14 [1,5,0,2,9,0,8,12,10,4,3] [13] [] t187760 = true := by
  decide +kernel
def t187759 : CertTree := (.conflictDup 3 6 7 9)
theorem t187759_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,13,10,4,3] [] [] t187759 = true := by
  decide +kernel
def t187758 : CertTree := (.conflictDup 1 4 5 7)
theorem t187758_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,8,0,10,4,3] [] [] t187758 = true := by
  decide +kernel
def t187757 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187757_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,0,10,4,3] [13] [] t187757 = true := by
  decide +kernel
def t187756 : CertTree := (.conflictDup 4 6 7 9)
theorem t187756_ok : checkTreeNode 12 85 14 [1,5,0,2,9,13,8,10,12,4,3] [] [] t187756 = true := by
  decide +kernel
def t187755 : CertTree := (.conflictDup 0 3 8 11)
theorem t187755_ok : checkTreeNode 12 85 14 [1,5,13,2,9,0,8,10,12,4,3] [] [] t187755 = true := by
  decide +kernel
def t187754 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187754_ok : checkTreeNode 12 85 14 [1,5,0,2,9,0,8,10,12,4,3] [13] [] t187754 = true := by
  decide +kernel
def t187753 : CertTree := (.conflictDup 5 7 8 11)
theorem t187753_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,10,13,4,3] [] [] t187753 = true := by
  decide +kernel
def t187752 : CertTree := (.conflictDup 1 3 6 8)
theorem t187752_ok : checkTreeNode 12 85 14 [1,5,13,2,9,12,8,10,0,4,3] [] [] t187752 = true := by
  decide +kernel
def t187751 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187751_ok : checkTreeNode 12 85 14 [1,5,0,2,9,12,8,10,0,4,3] [13] [] t187751 = true := by
  decide +kernel
def t187750 : CertTree := (.conflictDup 6 8 8 11)
theorem t187750_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,8,12,13,4,3] [] [] t187750 = true := by
  decide +kernel
def t187749 : CertTree := (.conflictDup 1 4 6 8)
theorem t187749_ok : checkTreeNode 12 85 14 [1,5,13,2,9,10,8,12,0,4,3] [] [] t187749 = true := by
  decide +kernel
def t187748 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187748_ok : checkTreeNode 12 85 14 [1,5,0,2,9,10,8,12,0,4,3] [13] [] t187748 = true := by
  decide +kernel
def t187747 : CertTree := (.branch false t202051 [(2,t202052),(7,t202053)])
theorem t187747_ok : checkTreeNode 12 85 14 [1,5,0,2,10,8,11,0,9,4,3] [] [] t187747 = true := by
  dsimp only [t187747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202051_ok,t202052_ok,t202053_ok]
  decide +kernel
def t187746 : CertTree := (.conflictDup 1 3 8 11)
theorem t187746_ok : checkTreeNode 12 85 14 [1,5,13,2,12,8,9,10,11,4,3] [] [] t187746 = true := by
  decide +kernel
def t187745 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t187745_ok : checkTreeNode 12 85 14 [1,5,0,2,12,8,9,10,11,4,3] [13] [] t187745 = true := by
  decide +kernel
def t187744 : CertTree := (.conflictDup 5 7 8 11)
theorem t187744_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,12,10,13,4,3] [] [] t187744 = true := by
  decide +kernel
def t187743 : CertTree := (.conflictDup 0 5 5 8)
theorem t187743_ok : checkTreeNode 12 85 14 [1,5,13,2,9,8,12,10,0,4,3] [] [] t187743 = true := by
  decide +kernel
def t187742 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187742_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,12,10,0,4,3] [13] [] t187742 = true := by
  decide +kernel
def t187741 : CertTree := (.conflictDup 4 6 8 10)
theorem t187741_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,10,12,13,4,3] [] [] t187741 = true := by
  decide +kernel
def t187740 : CertTree := (.conflictDup 0 5 5 8)
theorem t187740_ok : checkTreeNode 12 85 14 [1,5,13,2,9,8,10,12,0,4,3] [] [] t187740 = true := by
  decide +kernel
def t187739 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187739_ok : checkTreeNode 12 85 14 [1,5,0,2,9,8,10,12,0,4,3] [13] [] t187739 = true := by
  decide +kernel
def t160418 : CertTree := (.conflictDup 5 7 8 11)
theorem t160418_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,9,8,12,4,3] [] [] t160418 = true := by
  decide +kernel
def t160417 : CertTree := (.conflictDup 1 3 6 8)
theorem t160417_ok : checkTreeNode 12 85 13 [1,5,12,2,11,10,9,8,0,4,3] [] [] t160417 = true := by
  decide +kernel
def t160416 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160416_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,9,8,0,4,3] [12] [] t160416 = true := by
  decide +kernel
def t160415 : CertTree := (.branch false t187792 [(2,t187793),(5,t187794)])
theorem t160415_ok : checkTreeNode 12 85 13 [1,5,0,2,10,0,9,8,11,4,3] [] [] t160415 = true := by
  dsimp only [t160415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187792_ok,t187793_ok,t187794_ok]
  decide +kernel
def t160414 : CertTree := (.branch false t187789 [(2,t187790),(8,t187791)])
theorem t160414_ok : checkTreeNode 12 85 13 [1,5,0,2,10,11,9,8,0,4,3] [] [] t160414 = true := by
  dsimp only [t160414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187789_ok,t187790_ok,t187791_ok]
  decide +kernel
def t160413 : CertTree := (.conflictDup 3 5 8 10)
theorem t160413_ok : checkTreeNode 12 85 13 [1,5,0,2,12,9,11,8,10,4,3] [] [] t160413 = true := by
  decide +kernel
def t160412 : CertTree := (.conflictDup 1 3 8 11)
theorem t160412_ok : checkTreeNode 12 85 13 [1,5,12,2,0,9,11,8,10,4,3] [] [] t160412 = true := by
  decide +kernel
def t160411 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160411_ok : checkTreeNode 12 85 13 [1,5,0,2,0,9,11,8,10,4,3] [12] [] t160411 = true := by
  decide +kernel
def t160410 : CertTree := (.conflictDup 5 7 8 11)
theorem t160410_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,10,8,12,4,3] [] [] t160410 = true := by
  decide +kernel
def t160409 : CertTree := (.conflictDup 0 3 6 8)
theorem t160409_ok : checkTreeNode 12 85 13 [1,5,12,2,11,9,10,8,0,4,3] [] [] t160409 = true := by
  decide +kernel
def t160408 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160408_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,10,8,0,4,3] [12] [] t160408 = true := by
  decide +kernel
def t160407 : CertTree := (.branch false t187786 [(2,t187787),(5,t187788)])
theorem t160407_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,12,8,10,4,3] [] [] t160407 = true := by
  dsimp only [t160407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187786_ok,t187787_ok,t187788_ok]
  decide +kernel
def t160406 : CertTree := (.branch false t187783 [(2,t187784),(6,t187785)])
theorem t160406_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,0,8,10,4,3] [] [] t160406 = true := by
  dsimp only [t160406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187783_ok,t187784_ok,t187785_ok]
  decide +kernel
def t160405 : CertTree := (.conflictDup 1 3 8 11)
theorem t160405_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,0,8,10,4,3] [] [] t160405 = true := by
  decide +kernel
def t160404 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t160404_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,0,8,10,4,3] [12] [] t160404 = true := by
  decide +kernel
def t160403 : CertTree := (.branch false t187780 [(2,t187781),(5,t187782)])
theorem t160403_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,10,8,12,4,3] [] [] t160403 = true := by
  dsimp only [t160403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187780_ok,t187781_ok,t187782_ok]
  decide +kernel
def t160402 : CertTree := (.branch false t187777 [(2,t187778),(8,t187779)])
theorem t160402_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,10,8,0,4,3] [] [] t160402 = true := by
  dsimp only [t160402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187777_ok,t187778_ok,t187779_ok]
  decide +kernel
def t160401 : CertTree := (.conflictDup 0 3 6 8)
theorem t160401_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,10,8,0,4,3] [] [] t160401 = true := by
  decide +kernel
def t160400 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160400_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,10,8,0,4,3] [12] [] t160400 = true := by
  decide +kernel
def t160399 : CertTree := (.conflictDup 4 6 8 11)
theorem t160399_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,0,8,12,4,3] [] [] t160399 = true := by
  decide +kernel
def t160398 : CertTree := (.branch false t187774 [(2,t187775),(8,t187776)])
theorem t160398_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,12,8,0,4,3] [] [] t160398 = true := by
  dsimp only [t160398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187774_ok,t187775_ok,t187776_ok]
  decide +kernel
def t160397 : CertTree := (.conflictDup 1 4 4 6)
theorem t160397_ok : checkTreeNode 12 85 13 [1,5,12,2,9,10,0,8,0,4,3] [] [] t160397 = true := by
  decide +kernel
def t160396 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160396_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,0,8,0,4,3] [12] [] t160396 = true := by
  decide +kernel
def t160395 : CertTree := (.conflictDup 3 6 7 10)
theorem t160395_ok : checkTreeNode 12 85 13 [1,5,0,2,12,10,8,11,9,4,3] [] [] t160395 = true := by
  decide +kernel
def t160394 : CertTree := (.conflictDup 0 4 7 9)
theorem t160394_ok : checkTreeNode 12 85 13 [1,5,12,2,0,10,8,11,9,4,3] [] [] t160394 = true := by
  decide +kernel
def t160393 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160393_ok : checkTreeNode 12 85 13 [1,5,0,2,0,10,8,11,9,4,3] [12] [] t160393 = true := by
  decide +kernel
def t160392 : CertTree := (.advance 8 10 t187773)
theorem t160392_ok : checkTreeNode 12 85 13 [1,5,0,2,10,0,8,11,9,4,3] [] [] t160392 = true := by
  dsimp only [t160392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187773_ok]
  decide +kernel
def t160391 : CertTree := (.advance 8 10 t187772)
theorem t160391_ok : checkTreeNode 12 85 13 [1,5,0,2,10,11,8,0,9,4,3] [] [] t160391 = true := by
  dsimp only [t160391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187772_ok]
  decide +kernel
def t160390 : CertTree := (.conflictDup 4 6 7 9)
theorem t160390_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,8,9,12,4,3] [] [] t160390 = true := by
  decide +kernel
def t160389 : CertTree := (.conflictDup 1 3 6 8)
theorem t160389_ok : checkTreeNode 12 85 13 [1,5,12,2,11,10,8,9,0,4,3] [] [] t160389 = true := by
  decide +kernel
def t160388 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160388_ok : checkTreeNode 12 85 13 [1,5,0,2,11,10,8,9,0,4,3] [12] [] t160388 = true := by
  decide +kernel
def t160387 : CertTree := (.branch false t187769 [(2,t187770),(5,t187771)])
theorem t160387_ok : checkTreeNode 12 85 13 [1,5,0,2,10,0,8,9,11,4,3] [] [] t160387 = true := by
  dsimp only [t160387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187769_ok,t187770_ok,t187771_ok]
  decide +kernel
def t160386 : CertTree := (.branch false t187766 [(2,t187767),(8,t187768)])
theorem t160386_ok : checkTreeNode 12 85 13 [1,5,0,2,10,11,8,9,0,4,3] [] [] t160386 = true := by
  dsimp only [t160386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187766_ok,t187767_ok,t187768_ok]
  decide +kernel
def t160385 : CertTree := (.conflictDup 3 6 7 9)
theorem t160385_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,8,10,12,4,3] [] [] t160385 = true := by
  decide +kernel
def t160384 : CertTree := (.conflictDup 0 3 6 8)
theorem t160384_ok : checkTreeNode 12 85 13 [1,5,12,2,11,9,8,10,0,4,3] [] [] t160384 = true := by
  decide +kernel
def t160383 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t160383_ok : checkTreeNode 12 85 13 [1,5,0,2,11,9,8,10,0,4,3] [12] [] t160383 = true := by
  decide +kernel
def t160382 : CertTree := (.branch false t187763 [(2,t187764),(7,t187765)])
theorem t160382_ok : checkTreeNode 12 85 13 [1,5,0,2,10,9,8,0,11,4,3] [] [] t160382 = true := by
  dsimp only [t160382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187763_ok,t187764_ok,t187765_ok]
  decide +kernel
def t160381 : CertTree := (.branch false t187760 [(2,t187761),(5,t187762)])
theorem t160381_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,12,10,4,3] [] [] t160381 = true := by
  dsimp only [t160381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187760_ok,t187761_ok,t187762_ok]
  decide +kernel
def t160380 : CertTree := (.branch false t187757 [(2,t187758),(7,t187759)])
theorem t160380_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,8,0,10,4,3] [] [] t160380 = true := by
  dsimp only [t160380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187757_ok,t187758_ok,t187759_ok]
  decide +kernel
def t160379 : CertTree := (.conflictDup 1 3 8 11)
theorem t160379_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,8,0,10,4,3] [] [] t160379 = true := by
  decide +kernel
def t160378 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t160378_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,0,10,4,3] [12] [] t160378 = true := by
  decide +kernel
def t160377 : CertTree := (.branch false t187754 [(2,t187755),(5,t187756)])
theorem t160377_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,10,12,4,3] [] [] t160377 = true := by
  dsimp only [t160377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187754_ok,t187755_ok,t187756_ok]
  decide +kernel
def t160376 : CertTree := (.branch false t187751 [(2,t187752),(8,t187753)])
theorem t160376_ok : checkTreeNode 12 85 13 [1,5,0,2,9,12,8,10,0,4,3] [] [] t160376 = true := by
  dsimp only [t160376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187751_ok,t187752_ok,t187753_ok]
  decide +kernel
def t160375 : CertTree := (.conflictDup 0 3 6 8)
theorem t160375_ok : checkTreeNode 12 85 13 [1,5,12,2,9,0,8,10,0,4,3] [] [] t160375 = true := by
  decide +kernel
def t160374 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t160374_ok : checkTreeNode 12 85 13 [1,5,0,2,9,0,8,10,0,4,3] [12] [] t160374 = true := by
  decide +kernel
def t160373 : CertTree := (.conflictDup 4 6 8 11)
theorem t160373_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,8,0,12,4,3] [] [] t160373 = true := by
  decide +kernel
def t160372 : CertTree := (.branch false t187748 [(2,t187749),(8,t187750)])
theorem t160372_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,8,12,0,4,3] [] [] t160372 = true := by
  dsimp only [t160372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187748_ok,t187749_ok,t187750_ok]
  decide +kernel
def t160371 : CertTree := (.conflictDup 0 3 5 7)
theorem t160371_ok : checkTreeNode 12 85 13 [1,5,12,2,9,10,8,0,0,4,3] [] [] t160371 = true := by
  decide +kernel
def t160370 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160370_ok : checkTreeNode 12 85 13 [1,5,0,2,9,10,8,0,0,4,3] [12] [] t160370 = true := by
  decide +kernel
def t160369 : CertTree := (.conflictDup 4 6 7 9)
theorem t160369_ok : checkTreeNode 12 85 13 [1,5,0,2,12,8,10,11,9,4,3] [] [] t160369 = true := by
  decide +kernel
def t160368 : CertTree := (.conflictDup 0 4 7 9)
theorem t160368_ok : checkTreeNode 12 85 13 [1,5,12,2,0,8,10,11,9,4,3] [] [] t160368 = true := by
  decide +kernel
def t160367 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160367_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,10,11,9,4,3] [12] [] t160367 = true := by
  decide +kernel
def t160366 : CertTree := (.advance 8 10 t187747)
theorem t160366_ok : checkTreeNode 12 85 13 [1,5,0,2,10,8,11,0,9,4,3] [] [] t160366 = true := by
  dsimp only [t160366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187747_ok]
  decide +kernel
def t160365 : CertTree := (.branch false t187745 [(2,t187746)])
theorem t160365_ok : checkTreeNode 12 85 13 [1,5,0,2,12,8,9,10,11,4,3] [] [] t160365 = true := by
  dsimp only [t160365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187745_ok,t187746_ok]
  decide +kernel
def t160364 : CertTree := (.conflictDup 0 3 8 11)
theorem t160364_ok : checkTreeNode 12 85 13 [1,5,12,2,0,8,9,10,11,4,3] [] [] t160364 = true := by
  decide +kernel
def t160363 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t160363_ok : checkTreeNode 12 85 13 [1,5,0,2,0,8,9,10,11,4,3] [12] [] t160363 = true := by
  decide +kernel
def t160362 : CertTree := (.conflictDup 3 6 8 11)
theorem t160362_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,0,10,12,4,3] [] [] t160362 = true := by
  decide +kernel
def t160361 : CertTree := (.branch false t187742 [(2,t187743),(8,t187744)])
theorem t160361_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,12,10,0,4,3] [] [] t160361 = true := by
  dsimp only [t160361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187742_ok,t187743_ok,t187744_ok]
  decide +kernel
def t160360 : CertTree := (.conflictDup 1 3 4 6)
theorem t160360_ok : checkTreeNode 12 85 13 [1,5,12,2,9,8,0,10,0,4,3] [] [] t160360 = true := by
  decide +kernel
def t160359 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160359_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,0,10,0,4,3] [12] [] t160359 = true := by
  decide +kernel
def t160358 : CertTree := (.conflictDup 3 6 8 11)
theorem t160358_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,10,0,12,4,3] [] [] t160358 = true := by
  decide +kernel
def t160357 : CertTree := (.branch false t187739 [(2,t187740),(8,t187741)])
theorem t160357_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,10,12,0,4,3] [] [] t160357 = true := by
  dsimp only [t160357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187739_ok,t187740_ok,t187741_ok]
  decide +kernel
def t160356 : CertTree := (.conflictDup 0 3 5 7)
theorem t160356_ok : checkTreeNode 12 85 13 [1,5,12,2,9,8,10,0,0,4,3] [] [] t160356 = true := by
  decide +kernel
def t160355 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t160355_ok : checkTreeNode 12 85 13 [1,5,0,2,9,8,10,0,0,4,3] [12] [] t160355 = true := by
  decide +kernel
def t122058 : CertTree := (.conflictDup 5 7 7 10)
theorem t122058_ok : checkTreeNode 12 85 12 [1,5,0,2,0,11,10,8,9,4,3] [] [] t122058 = true := by
  decide +kernel
def t122057 : CertTree := (.conflictDup 3 5 8 10)
theorem t122057_ok : checkTreeNode 12 85 12 [1,5,0,2,11,0,10,8,9,4,3] [] [] t122057 = true := by
  decide +kernel
def t122056 : CertTree := (.conflictDup 1 3 8 11)
theorem t122056_ok : checkTreeNode 12 85 12 [1,5,11,2,0,0,10,8,9,4,3] [] [] t122056 = true := by
  decide +kernel
def t122055 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122055_ok : checkTreeNode 12 85 12 [1,5,0,2,0,0,10,8,9,4,3] [11] [] t122055 = true := by
  decide +kernel
def t122054 : CertTree := (.conflictDup 5 7 7 10)
theorem t122054_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,11,8,9,4,3] [] [] t122054 = true := by
  decide +kernel
def t122053 : CertTree := (.conflictDup 3 5 8 10)
theorem t122053_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,0,8,9,4,3] [] [] t122053 = true := by
  decide +kernel
def t122052 : CertTree := (.conflictDup 1 3 8 11)
theorem t122052_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,0,8,9,4,3] [] [] t122052 = true := by
  decide +kernel
def t122051 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122051_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,0,8,9,4,3] [11] [] t122051 = true := by
  decide +kernel
def t122050 : CertTree := (.conflictDup 5 7 7 9)
theorem t122050_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,8,11,4,3] [] [] t122050 = true := by
  decide +kernel
def t122049 : CertTree := (.branch false t160416 [(2,t160417),(8,t160418)])
theorem t122049_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,9,8,0,4,3] [] [] t122049 = true := by
  dsimp only [t122049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160416_ok,t160417_ok,t160418_ok]
  decide +kernel
def t122048 : CertTree := (.conflictDup 0 3 6 8)
theorem t122048_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,9,8,0,4,3] [] [] t122048 = true := by
  decide +kernel
def t122047 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122047_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,9,8,0,4,3] [11] [] t122047 = true := by
  decide +kernel
def t122046 : CertTree := (.advance 3 5 t160415)
theorem t122046_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,9,8,11,4,3] [] [] t122046 = true := by
  dsimp only [t122046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160415_ok]
  decide +kernel
def t122045 : CertTree := (.advance 3 5 t160414)
theorem t122045_ok : checkTreeNode 12 85 12 [1,5,0,2,10,11,9,8,0,4,3] [] [] t122045 = true := by
  dsimp only [t122045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160414_ok]
  decide +kernel
def t122044 : CertTree := (.conflictDup 0 3 6 8)
theorem t122044_ok : checkTreeNode 12 85 12 [1,5,11,2,10,0,9,8,0,4,3] [] [] t122044 = true := by
  decide +kernel
def t122043 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122043_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,9,8,0,4,3] [11] [] t122043 = true := by
  decide +kernel
def t122042 : CertTree := (.branch false t160411 [(2,t160412),(4,t160413)])
theorem t122042_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,11,8,10,4,3] [] [] t122042 = true := by
  dsimp only [t122042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160411_ok,t160412_ok,t160413_ok]
  decide +kernel
def t122041 : CertTree := (.conflictDup 3 6 7 10)
theorem t122041_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,0,8,10,4,3] [] [] t122041 = true := by
  decide +kernel
def t122040 : CertTree := (.conflictDup 0 3 8 11)
theorem t122040_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,0,8,10,4,3] [] [] t122040 = true := by
  decide +kernel
def t122039 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122039_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,0,8,10,4,3] [11] [] t122039 = true := by
  decide +kernel
def t122038 : CertTree := (.conflictDup 6 8 8 11)
theorem t122038_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,8,11,4,3] [] [] t122038 = true := by
  decide +kernel
def t122037 : CertTree := (.branch false t160408 [(2,t160409),(8,t160410)])
theorem t122037_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,10,8,0,4,3] [] [] t122037 = true := by
  dsimp only [t122037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160408_ok,t160409_ok,t160410_ok]
  decide +kernel
def t122036 : CertTree := (.conflictDup 1 4 6 8)
theorem t122036_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,10,8,0,4,3] [] [] t122036 = true := by
  decide +kernel
def t122035 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122035_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,10,8,0,4,3] [11] [] t122035 = true := by
  decide +kernel
def t122034 : CertTree := (.conflictDup 4 6 7 9)
theorem t122034_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,0,8,11,4,3] [] [] t122034 = true := by
  decide +kernel
def t122033 : CertTree := (.conflictDup 4 6 6 8)
theorem t122033_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,11,8,0,4,3] [] [] t122033 = true := by
  decide +kernel
def t122032 : CertTree := (.conflictDup 0 4 4 6)
theorem t122032_ok : checkTreeNode 12 85 12 [1,5,11,2,10,9,0,8,0,4,3] [] [] t122032 = true := by
  decide +kernel
def t122031 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t122031_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,0,8,0,4,3] [11] [] t122031 = true := by
  decide +kernel
def t122030 : CertTree := (.branch false t160404 [(2,t160405),(5,t160406),(6,t160407)])
theorem t122030_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,0,8,10,4,3] [] [] t122030 = true := by
  dsimp only [t122030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160404_ok,t160405_ok,t160406_ok,t160407_ok]
  decide +kernel
def t122029 : CertTree := (.branch false t160400 [(2,t160401),(5,t160402),(8,t160403)])
theorem t122029_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,10,8,0,4,3] [] [] t122029 = true := by
  dsimp only [t122029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160400_ok,t160401_ok,t160402_ok,t160403_ok]
  decide +kernel
def t122028 : CertTree := (.branch false t160396 [(2,t160397),(6,t160398),(8,t160399)])
theorem t122028_ok : checkTreeNode 12 85 12 [1,5,0,2,9,10,0,8,0,4,3] [] [] t122028 = true := by
  dsimp only [t122028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160396_ok,t160397_ok,t160398_ok,t160399_ok]
  decide +kernel
def t122027 : CertTree := (.conflictDup 5 7 7 9)
theorem t122027_ok : checkTreeNode 12 85 12 [1,5,0,2,0,11,8,10,9,4,3] [] [] t122027 = true := by
  decide +kernel
def t122026 : CertTree := (.conflictDup 3 5 8 10)
theorem t122026_ok : checkTreeNode 12 85 12 [1,5,0,2,11,0,8,10,9,4,3] [] [] t122026 = true := by
  decide +kernel
def t122025 : CertTree := (.conflictDup 1 3 8 11)
theorem t122025_ok : checkTreeNode 12 85 12 [1,5,11,2,0,0,8,10,9,4,3] [] [] t122025 = true := by
  decide +kernel
def t122024 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t122024_ok : checkTreeNode 12 85 12 [1,5,0,2,0,0,8,10,9,4,3] [11] [] t122024 = true := by
  decide +kernel
def t122023 : CertTree := (.branch false t160393 [(2,t160394),(4,t160395)])
theorem t122023_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,11,9,4,3] [] [] t122023 = true := by
  dsimp only [t122023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160393_ok,t160394_ok,t160395_ok]
  decide +kernel
def t122022 : CertTree := (.conflictDup 3 5 8 10)
theorem t122022_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,8,0,9,4,3] [] [] t122022 = true := by
  decide +kernel
def t122021 : CertTree := (.conflictDup 1 3 8 11)
theorem t122021_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,8,0,9,4,3] [] [] t122021 = true := by
  decide +kernel
def t122020 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t122020_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,0,9,4,3] [11] [] t122020 = true := by
  decide +kernel
def t122019 : CertTree := (.advance 3 5 t160392)
theorem t122019_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,8,11,9,4,3] [] [] t122019 = true := by
  dsimp only [t122019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160392_ok]
  decide +kernel
def t122018 : CertTree := (.advance 3 5 t160391)
theorem t122018_ok : checkTreeNode 12 85 12 [1,5,0,2,10,11,8,0,9,4,3] [] [] t122018 = true := by
  dsimp only [t122018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160391_ok]
  decide +kernel
def t122017 : CertTree := (.conflictDup 1 3 8 11)
theorem t122017_ok : checkTreeNode 12 85 12 [1,5,11,2,10,0,8,0,9,4,3] [] [] t122017 = true := by
  decide +kernel
def t122016 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t122016_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,8,0,9,4,3] [11] [] t122016 = true := by
  decide +kernel
def t122015 : CertTree := (.conflictDup 5 7 8 11)
theorem t122015_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,9,11,4,3] [] [] t122015 = true := by
  decide +kernel
def t122014 : CertTree := (.branch false t160388 [(2,t160389),(8,t160390)])
theorem t122014_ok : checkTreeNode 12 85 12 [1,5,0,2,11,10,8,9,0,4,3] [] [] t122014 = true := by
  dsimp only [t122014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160388_ok,t160389_ok,t160390_ok]
  decide +kernel
def t122013 : CertTree := (.conflictDup 0 3 6 8)
theorem t122013_ok : checkTreeNode 12 85 12 [1,5,11,2,0,10,8,9,0,4,3] [] [] t122013 = true := by
  decide +kernel
def t122012 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122012_ok : checkTreeNode 12 85 12 [1,5,0,2,0,10,8,9,0,4,3] [11] [] t122012 = true := by
  decide +kernel
def t122011 : CertTree := (.advance 3 5 t160387)
theorem t122011_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,8,9,11,4,3] [] [] t122011 = true := by
  dsimp only [t122011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160387_ok]
  decide +kernel
def t122010 : CertTree := (.advance 3 5 t160386)
theorem t122010_ok : checkTreeNode 12 85 12 [1,5,0,2,10,11,8,9,0,4,3] [] [] t122010 = true := by
  dsimp only [t122010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160386_ok]
  decide +kernel
def t122009 : CertTree := (.conflictDup 0 3 6 8)
theorem t122009_ok : checkTreeNode 12 85 12 [1,5,11,2,10,0,8,9,0,4,3] [] [] t122009 = true := by
  decide +kernel
def t122008 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t122008_ok : checkTreeNode 12 85 12 [1,5,0,2,10,0,8,9,0,4,3] [11] [] t122008 = true := by
  decide +kernel
def t122007 : CertTree := (.conflictDup 6 8 8 11)
theorem t122007_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,10,11,4,3] [] [] t122007 = true := by
  decide +kernel
def t122006 : CertTree := (.branch false t160383 [(2,t160384),(8,t160385)])
theorem t122006_ok : checkTreeNode 12 85 12 [1,5,0,2,11,9,8,10,0,4,3] [] [] t122006 = true := by
  dsimp only [t122006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160383_ok,t160384_ok,t160385_ok]
  decide +kernel
def t122005 : CertTree := (.conflictDup 1 4 6 8)
theorem t122005_ok : checkTreeNode 12 85 12 [1,5,11,2,0,9,8,10,0,4,3] [] [] t122005 = true := by
  decide +kernel
def t122004 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122004_ok : checkTreeNode 12 85 12 [1,5,0,2,0,9,8,10,0,4,3] [11] [] t122004 = true := by
  decide +kernel
def t122003 : CertTree := (.advance 3 5 t160382)
theorem t122003_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,8,0,11,4,3] [] [] t122003 = true := by
  dsimp only [t122003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160382_ok]
  decide +kernel
def t122002 : CertTree := (.conflictDup 4 6 6 8)
theorem t122002_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,8,11,0,4,3] [] [] t122002 = true := by
  decide +kernel
def t122001 : CertTree := (.conflictDup 0 3 5 7)
theorem t122001_ok : checkTreeNode 12 85 12 [1,5,11,2,10,9,8,0,0,4,3] [] [] t122001 = true := by
  decide +kernel
def t122000 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t122000_ok : checkTreeNode 12 85 12 [1,5,0,2,10,9,8,0,0,4,3] [11] [] t122000 = true := by
  decide +kernel
def t121999 : CertTree := (.branch false t160378 [(2,t160379),(5,t160380),(7,t160381)])
theorem t121999_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,8,0,10,4,3] [] [] t121999 = true := by
  dsimp only [t121999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160378_ok,t160379_ok,t160380_ok,t160381_ok]
  decide +kernel
def t121998 : CertTree := (.branch false t160374 [(2,t160375),(5,t160376),(8,t160377)])
theorem t121998_ok : checkTreeNode 12 85 12 [1,5,0,2,9,0,8,10,0,4,3] [] [] t121998 = true := by
  dsimp only [t121998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160374_ok,t160375_ok,t160376_ok,t160377_ok]
  decide +kernel
def t121997 : CertTree := (.branch false t160370 [(2,t160371),(7,t160372),(8,t160373)])
theorem t121997_ok : checkTreeNode 12 85 12 [1,5,0,2,9,10,8,0,0,4,3] [] [] t121997 = true := by
  dsimp only [t121997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160370_ok,t160371_ok,t160372_ok,t160373_ok]
  decide +kernel
def t121996 : CertTree := (.conflictDup 5 7 7 9)
theorem t121996_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,11,10,9,4,3] [] [] t121996 = true := by
  decide +kernel
def t121995 : CertTree := (.conflictDup 3 5 8 10)
theorem t121995_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,0,10,9,4,3] [] [] t121995 = true := by
  decide +kernel
def t121994 : CertTree := (.conflictDup 1 3 8 11)
theorem t121994_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,0,10,9,4,3] [] [] t121994 = true := by
  decide +kernel
def t121993 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121993_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,0,10,9,4,3] [11] [] t121993 = true := by
  decide +kernel
def t121992 : CertTree := (.branch false t160367 [(2,t160368),(4,t160369)])
theorem t121992_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,11,9,4,3] [] [] t121992 = true := by
  dsimp only [t121992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160367_ok,t160368_ok,t160369_ok]
  decide +kernel
def t121991 : CertTree := (.conflictDup 3 5 8 10)
theorem t121991_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,10,0,9,4,3] [] [] t121991 = true := by
  decide +kernel
def t121990 : CertTree := (.conflictDup 1 3 8 11)
theorem t121990_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,10,0,9,4,3] [] [] t121990 = true := by
  decide +kernel
def t121989 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t121989_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,0,9,4,3] [11] [] t121989 = true := by
  decide +kernel
def t121988 : CertTree := (.conflictDup 3 6 7 9)
theorem t121988_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,0,11,9,4,3] [] [] t121988 = true := by
  decide +kernel
def t121987 : CertTree := (.advance 3 5 t160366)
theorem t121987_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,11,0,9,4,3] [] [] t121987 = true := by
  dsimp only [t121987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160366_ok]
  decide +kernel
def t121986 : CertTree := (.conflictDup 1 3 8 11)
theorem t121986_ok : checkTreeNode 12 85 12 [1,5,11,2,10,8,0,0,9,4,3] [] [] t121986 = true := by
  decide +kernel
def t121985 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t121985_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,0,0,9,4,3] [11] [] t121985 = true := by
  decide +kernel
def t121984 : CertTree := (.conflictDup 5 7 7 9)
theorem t121984_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,11,9,10,4,3] [] [] t121984 = true := by
  decide +kernel
def t121983 : CertTree := (.conflictDup 4 6 7 9)
theorem t121983_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,0,9,10,4,3] [] [] t121983 = true := by
  decide +kernel
def t121982 : CertTree := (.conflictDup 0 3 8 11)
theorem t121982_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,0,9,10,4,3] [] [] t121982 = true := by
  decide +kernel
def t121981 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t121981_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,0,9,10,4,3] [11] [] t121981 = true := by
  decide +kernel
def t121980 : CertTree := (.conflictDup 5 7 8 11)
theorem t121980_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,9,11,4,3] [] [] t121980 = true := by
  decide +kernel
def t121979 : CertTree := (.conflictDup 4 6 6 8)
theorem t121979_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,10,9,0,4,3] [] [] t121979 = true := by
  decide +kernel
def t121978 : CertTree := (.conflictDup 0 4 6 8)
theorem t121978_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,10,9,0,4,3] [] [] t121978 = true := by
  decide +kernel
def t121977 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121977_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,10,9,0,4,3] [11] [] t121977 = true := by
  decide +kernel
def t121976 : CertTree := (.conflictDup 4 6 8 11)
theorem t121976_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,0,9,11,4,3] [] [] t121976 = true := by
  decide +kernel
def t121975 : CertTree := (.conflictDup 3 6 6 8)
theorem t121975_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,11,9,0,4,3] [] [] t121975 = true := by
  decide +kernel
def t121974 : CertTree := (.conflictDup 1 4 4 6)
theorem t121974_ok : checkTreeNode 12 85 12 [1,5,11,2,10,8,0,9,0,4,3] [] [] t121974 = true := by
  decide +kernel
def t121973 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t121973_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,0,9,0,4,3] [11] [] t121973 = true := by
  decide +kernel
def t121972 : CertTree := (.branch false t160363 [(2,t160364),(4,t160365)])
theorem t121972_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,10,11,4,3] [] [] t121972 = true := by
  dsimp only [t121972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160363_ok,t160364_ok,t160365_ok]
  decide +kernel
def t121971 : CertTree := (.conflictDup 4 6 6 8)
theorem t121971_ok : checkTreeNode 12 85 12 [1,5,0,2,11,8,9,10,0,4,3] [] [] t121971 = true := by
  decide +kernel
def t121970 : CertTree := (.conflictDup 0 4 6 8)
theorem t121970_ok : checkTreeNode 12 85 12 [1,5,11,2,0,8,9,10,0,4,3] [] [] t121970 = true := by
  decide +kernel
def t121969 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t121969_ok : checkTreeNode 12 85 12 [1,5,0,2,0,8,9,10,0,4,3] [11] [] t121969 = true := by
  decide +kernel
def t121968 : CertTree := (.conflictDup 4 6 8 11)
theorem t121968_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,9,0,11,4,3] [] [] t121968 = true := by
  decide +kernel
def t121967 : CertTree := (.conflictDup 3 6 6 8)
theorem t121967_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,9,11,0,4,3] [] [] t121967 = true := by
  decide +kernel
def t121966 : CertTree := (.conflictDup 0 3 5 7)
theorem t121966_ok : checkTreeNode 12 85 12 [1,5,11,2,10,8,9,0,0,4,3] [] [] t121966 = true := by
  decide +kernel
def t121965 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t121965_ok : checkTreeNode 12 85 12 [1,5,0,2,10,8,9,0,0,4,3] [11] [] t121965 = true := by
  decide +kernel
def t121964 : CertTree := (.branch false t160359 [(2,t160360),(6,t160361),(8,t160362)])
theorem t121964_ok : checkTreeNode 12 85 12 [1,5,0,2,9,8,0,10,0,4,3] [] [] t121964 = true := by
  dsimp only [t121964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160359_ok,t160360_ok,t160361_ok,t160362_ok]
  decide +kernel
def t121963 : CertTree := (.branch false t160355 [(2,t160356),(7,t160357),(8,t160358)])
theorem t121963_ok : checkTreeNode 12 85 12 [1,5,0,2,9,8,10,0,0,4,3] [] [] t121963 = true := by
  dsimp only [t121963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160355_ok,t160356_ok,t160357_ok,t160358_ok]
  decide +kernel
def t85061 : CertTree := (.branch false t122055 [(2,t122056),(4,t122057),(5,t122058)])
theorem t85061_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,10,8,9,4,3] [] [] t85061 = true := by
  dsimp only [t85061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122055_ok,t122056_ok,t122057_ok,t122058_ok]
  decide +kernel
def t85060 : CertTree := (.branch false t122051 [(2,t122052),(4,t122053),(6,t122054)])
theorem t85060_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,0,8,9,4,3] [] [] t85060 = true := by
  dsimp only [t85060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122051_ok,t122052_ok,t122053_ok,t122054_ok]
  decide +kernel
def t85059 : CertTree := (.dual 10003 [(1429,p 0x133c631431882c418820c2),(4285,p 0x1e318c)] [])
theorem t85059_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,0,8,9,4,3] [] [] t85059 = true := by
  decide +kernel
def t85058 : CertTree := (.conflictDup 0 3 8 11)
theorem t85058_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,0,8,9,4,3] [] [] t85058 = true := by
  decide +kernel
def t85057 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t85057_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,0,8,9,4,3] [10] [] t85057 = true := by
  decide +kernel
def t85056 : CertTree := (.conflictDup 6 8 8 11)
theorem t85056_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,8,10,4,3] [] [] t85056 = true := by
  decide +kernel
def t85055 : CertTree := (.branch false t122047 [(2,t122048),(4,t122049),(8,t122050)])
theorem t85055_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,9,8,0,4,3] [] [] t85055 = true := by
  dsimp only [t85055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122047_ok,t122048_ok,t122049_ok,t122050_ok]
  decide +kernel
def t85054 : CertTree := (.branch false t122043 [(2,t122044),(5,t122045),(8,t122046)])
theorem t85054_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,9,8,0,4,3] [] [] t85054 = true := by
  dsimp only [t85054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122043_ok,t122044_ok,t122045_ok,t122046_ok]
  decide +kernel
def t85053 : CertTree := (.conflictDup 1 4 6 8)
theorem t85053_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,9,8,0,4,3] [] [] t85053 = true := by
  decide +kernel
def t85052 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t85052_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,9,8,0,4,3] [10] [] t85052 = true := by
  decide +kernel
def t85051 : CertTree := (.branch false t122039 [(2,t122040),(4,t122041),(6,t122042)])
theorem t85051_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,8,10,4,3] [] [] t85051 = true := by
  dsimp only [t85051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122039_ok,t122040_ok,t122041_ok,t122042_ok]
  decide +kernel
def t85050 : CertTree := (.branch false t122035 [(2,t122036),(4,t122037),(8,t122038)])
theorem t85050_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,10,8,0,4,3] [] [] t85050 = true := by
  dsimp only [t85050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122035_ok,t122036_ok,t122037_ok,t122038_ok]
  decide +kernel
def t85049 : CertTree := (.branch false t122031 [(2,t122032),(6,t122033),(8,t122034)])
theorem t85049_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,0,8,0,4,3] [] [] t85049 = true := by
  dsimp only [t85049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122031_ok,t122032_ok,t122033_ok,t122034_ok]
  decide +kernel
def t85048 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t85048_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,0,8,0,4,3] [] [] t85048 = true := by
  decide +kernel
def t85047 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t85047_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,0,8,0,4,3] [10] [] t85047 = true := by
  decide +kernel
def t85046 : CertTree := (.advance 3 5 t122030)
theorem t85046_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,0,8,10,4,3] [] [] t85046 = true := by
  dsimp only [t85046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122030_ok]
  decide +kernel
def t85045 : CertTree := (.advance 3 5 t122029)
theorem t85045_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,10,8,0,4,3] [] [] t85045 = true := by
  dsimp only [t85045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122029_ok]
  decide +kernel
def t85044 : CertTree := (.advance 3 5 t122028)
theorem t85044_ok : checkTreeNode 12 85 11 [1,5,0,2,9,10,0,8,0,4,3] [] [] t85044 = true := by
  dsimp only [t85044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122028_ok]
  decide +kernel
def t85043 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85043_ok : checkTreeNode 12 85 11 [1,5,10,2,9,0,0,8,0,4,3] [] [] t85043 = true := by
  decide +kernel
def t85042 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t85042_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,0,8,0,4,3] [10] [] t85042 = true := by
  decide +kernel
def t85041 : CertTree := (.branch false t122024 [(2,t122025),(4,t122026),(5,t122027)])
theorem t85041_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,10,9,4,3] [] [] t85041 = true := by
  dsimp only [t85041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122024_ok,t122025_ok,t122026_ok,t122027_ok]
  decide +kernel
def t85040 : CertTree := (.branch false t122020 [(2,t122021),(4,t122022),(7,t122023)])
theorem t85040_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,8,0,9,4,3] [] [] t85040 = true := by
  dsimp only [t85040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122020_ok,t122021_ok,t122022_ok,t122023_ok]
  decide +kernel
def t85039 : CertTree := (.branch false t122016 [(2,t122017),(5,t122018),(7,t122019)])
theorem t85039_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,8,0,9,4,3] [] [] t85039 = true := by
  dsimp only [t85039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122016_ok,t122017_ok,t122018_ok,t122019_ok]
  decide +kernel
def t85038 : CertTree := (.conflictDup 0 3 8 11)
theorem t85038_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,8,0,9,4,3] [] [] t85038 = true := by
  decide +kernel
def t85037 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t85037_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,0,9,4,3] [10] [] t85037 = true := by
  decide +kernel
def t85036 : CertTree := (.conflictDup 6 8 8 11)
theorem t85036_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,9,10,4,3] [] [] t85036 = true := by
  decide +kernel
def t85035 : CertTree := (.branch false t122012 [(2,t122013),(4,t122014),(8,t122015)])
theorem t85035_ok : checkTreeNode 12 85 11 [1,5,0,2,0,10,8,9,0,4,3] [] [] t85035 = true := by
  dsimp only [t85035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122012_ok,t122013_ok,t122014_ok,t122015_ok]
  decide +kernel
def t85034 : CertTree := (.branch false t122008 [(2,t122009),(5,t122010),(8,t122011)])
theorem t85034_ok : checkTreeNode 12 85 11 [1,5,0,2,10,0,8,9,0,4,3] [] [] t85034 = true := by
  dsimp only [t85034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122008_ok,t122009_ok,t122010_ok,t122011_ok]
  decide +kernel
def t85033 : CertTree := (.conflictDup 1 4 6 8)
theorem t85033_ok : checkTreeNode 12 85 11 [1,5,10,2,0,0,8,9,0,4,3] [] [] t85033 = true := by
  decide +kernel
def t85032 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t85032_ok : checkTreeNode 12 85 11 [1,5,0,2,0,0,8,9,0,4,3] [10] [] t85032 = true := by
  decide +kernel
def t85031 : CertTree := (.conflictDup 5 7 8 11)
theorem t85031_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,0,10,4,3] [] [] t85031 = true := by
  decide +kernel
def t85030 : CertTree := (.branch false t122004 [(2,t122005),(4,t122006),(8,t122007)])
theorem t85030_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,10,0,4,3] [] [] t85030 = true := by
  dsimp only [t85030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122004_ok,t122005_ok,t122006_ok,t122007_ok]
  decide +kernel
def t85029 : CertTree := (.branch false t122000 [(2,t122001),(7,t122002),(8,t122003)])
theorem t85029_ok : checkTreeNode 12 85 11 [1,5,0,2,10,9,8,0,0,4,3] [] [] t85029 = true := by
  dsimp only [t85029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122000_ok,t122001_ok,t122002_ok,t122003_ok]
  decide +kernel
def t85028 : CertTree := (.conflictDup 1 4 5 7)
theorem t85028_ok : checkTreeNode 12 85 11 [1,5,10,2,0,9,8,0,0,4,3] [] [] t85028 = true := by
  decide +kernel
def t85027 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t85027_ok : checkTreeNode 12 85 11 [1,5,0,2,0,9,8,0,0,4,3] [10] [] t85027 = true := by
  decide +kernel
def t85026 : CertTree := (.advance 3 5 t121999)
theorem t85026_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,8,0,10,4,3] [] [] t85026 = true := by
  dsimp only [t85026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121999_ok]
  decide +kernel
def t85025 : CertTree := (.advance 3 5 t121998)
theorem t85025_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,8,10,0,4,3] [] [] t85025 = true := by
  dsimp only [t85025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121998_ok]
  decide +kernel
def t85024 : CertTree := (.advance 3 5 t121997)
theorem t85024_ok : checkTreeNode 12 85 11 [1,5,0,2,9,10,8,0,0,4,3] [] [] t85024 = true := by
  dsimp only [t85024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121997_ok]
  decide +kernel
def t85023 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t85023_ok : checkTreeNode 12 85 11 [1,5,10,2,9,0,8,0,0,4,3] [] [] t85023 = true := by
  decide +kernel
def t85022 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t85022_ok : checkTreeNode 12 85 11 [1,5,0,2,9,0,8,0,0,4,3] [10] [] t85022 = true := by
  decide +kernel
def t85021 : CertTree := (.branch false t121993 [(2,t121994),(4,t121995),(6,t121996)])
theorem t85021_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,10,9,4,3] [] [] t85021 = true := by
  dsimp only [t85021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121993_ok,t121994_ok,t121995_ok,t121996_ok]
  decide +kernel
def t85020 : CertTree := (.branch false t121989 [(2,t121990),(4,t121991),(7,t121992)])
theorem t85020_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,10,0,9,4,3] [] [] t85020 = true := by
  dsimp only [t85020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121989_ok,t121990_ok,t121991_ok,t121992_ok]
  decide +kernel
def t85019 : CertTree := (.branch false t121985 [(2,t121986),(6,t121987),(7,t121988)])
theorem t85019_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,0,0,9,4,3] [] [] t85019 = true := by
  dsimp only [t85019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121985_ok,t121986_ok,t121987_ok,t121988_ok]
  decide +kernel
def t85018 : CertTree := (.conflictDup 0 3 8 11)
theorem t85018_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,0,0,9,4,3] [] [] t85018 = true := by
  decide +kernel
def t85017 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t85017_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,0,9,4,3] [10] [] t85017 = true := by
  decide +kernel
def t85016 : CertTree := (.branch false t121981 [(2,t121982),(4,t121983),(6,t121984)])
theorem t85016_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,9,10,4,3] [] [] t85016 = true := by
  dsimp only [t85016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121981_ok,t121982_ok,t121983_ok,t121984_ok]
  decide +kernel
def t85015 : CertTree := (.branch false t121977 [(2,t121978),(4,t121979),(8,t121980)])
theorem t85015_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,10,9,0,4,3] [] [] t85015 = true := by
  dsimp only [t85015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121977_ok,t121978_ok,t121979_ok,t121980_ok]
  decide +kernel
def t85014 : CertTree := (.branch false t121973 [(2,t121974),(6,t121975),(8,t121976)])
theorem t85014_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,0,9,0,4,3] [] [] t85014 = true := by
  dsimp only [t85014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121973_ok,t121974_ok,t121975_ok,t121976_ok]
  decide +kernel
def t85013 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t85013_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,0,9,0,4,3] [] [] t85013 = true := by
  decide +kernel
def t85012 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t85012_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,0,9,0,4,3] [10] [] t85012 = true := by
  decide +kernel
def t85011 : CertTree := (.conflictDup 5 7 8 11)
theorem t85011_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,0,10,4,3] [] [] t85011 = true := by
  decide +kernel
def t85010 : CertTree := (.branch false t121969 [(2,t121970),(4,t121971),(8,t121972)])
theorem t85010_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,10,0,4,3] [] [] t85010 = true := by
  dsimp only [t85010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121969_ok,t121970_ok,t121971_ok,t121972_ok]
  decide +kernel
def t85009 : CertTree := (.branch false t121965 [(2,t121966),(7,t121967),(8,t121968)])
theorem t85009_ok : checkTreeNode 12 85 11 [1,5,0,2,10,8,9,0,0,4,3] [] [] t85009 = true := by
  dsimp only [t85009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121965_ok,t121966_ok,t121967_ok,t121968_ok]
  decide +kernel
def t85008 : CertTree := (.conflictDup 1 4 5 7)
theorem t85008_ok : checkTreeNode 12 85 11 [1,5,10,2,0,8,9,0,0,4,3] [] [] t85008 = true := by
  decide +kernel
def t85007 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t85007_ok : checkTreeNode 12 85 11 [1,5,0,2,0,8,9,0,0,4,3] [10] [] t85007 = true := by
  decide +kernel
def t85006 : CertTree := (.conflictDup 4 6 8 11)
theorem t85006_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,0,10,4,3] [] [] t85006 = true := by
  decide +kernel
def t85005 : CertTree := (.advance 3 5 t121964)
theorem t85005_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,10,0,4,3] [] [] t85005 = true := by
  dsimp only [t85005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121964_ok]
  decide +kernel
def t85004 : CertTree := (.advance 3 5 t121963)
theorem t85004_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,10,0,0,4,3] [] [] t85004 = true := by
  dsimp only [t85004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t121963_ok]
  decide +kernel
def t85003 : CertTree := (.conflictDup 1 4 4 6)
theorem t85003_ok : checkTreeNode 12 85 11 [1,5,10,2,9,8,0,0,0,4,3] [] [] t85003 = true := by
  decide +kernel
def t85002 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t85002_ok : checkTreeNode 12 85 11 [1,5,0,2,9,8,0,0,0,4,3] [10] [] t85002 = true := by
  decide +kernel
def t49058 : CertTree := (.branch false t85057 [(2,t85058),(4,t85059),(5,t85060),(6,t85061)])
theorem t49058_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,8,9,4,3] [] [] t49058 = true := by
  dsimp only [t49058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85057_ok,t85058_ok,t85059_ok,t85060_ok,t85061_ok]
  decide +kernel
def t49057 : CertTree := (.branch false t85052 [(2,t85053),(4,t85054),(5,t85055),(8,t85056)])
theorem t49057_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,9,8,0,4,3] [] [] t49057 = true := by
  dsimp only [t49057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85052_ok,t85053_ok,t85054_ok,t85055_ok,t85056_ok]
  decide +kernel
def t49056 : CertTree := (.branch false t85047 [(2,t85048),(4,t85049),(6,t85050),(8,t85051)])
theorem t49056_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,0,8,0,4,3] [] [] t49056 = true := by
  dsimp only [t49056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85047_ok,t85048_ok,t85049_ok,t85050_ok,t85051_ok]
  decide +kernel
def t49055 : CertTree := (.branch false t85042 [(2,t85043),(5,t85044),(6,t85045),(8,t85046)])
theorem t49055_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,0,8,0,4,3] [] [] t49055 = true := by
  dsimp only [t49055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85042_ok,t85043_ok,t85044_ok,t85045_ok,t85046_ok]
  decide +kernel
def t49054 : CertTree := (.dual 7 [(1,p 0xb96941344d18a40a51852882942)] [])
theorem t49054_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,0,8,0,4,3] [] [] t49054 = true := by
  decide +kernel
def t49053 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t49053_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,0,8,0,4,3] [9] [] t49053 = true := by
  decide +kernel
def t49052 : CertTree := (.branch false t85037 [(2,t85038),(4,t85039),(5,t85040),(7,t85041)])
theorem t49052_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,0,9,4,3] [] [] t49052 = true := by
  dsimp only [t49052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85037_ok,t85038_ok,t85039_ok,t85040_ok,t85041_ok]
  decide +kernel
def t49051 : CertTree := (.branch false t85032 [(2,t85033),(4,t85034),(5,t85035),(8,t85036)])
theorem t49051_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,9,0,4,3] [] [] t49051 = true := by
  dsimp only [t49051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85032_ok,t85033_ok,t85034_ok,t85035_ok,t85036_ok]
  decide +kernel
def t49050 : CertTree := (.branch false t85027 [(2,t85028),(4,t85029),(7,t85030),(8,t85031)])
theorem t49050_ok : checkTreeNode 12 85 10 [1,5,0,2,0,9,8,0,0,4,3] [] [] t49050 = true := by
  dsimp only [t49050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85027_ok,t85028_ok,t85029_ok,t85030_ok,t85031_ok]
  decide +kernel
def t49049 : CertTree := (.branch false t85022 [(2,t85023),(5,t85024),(7,t85025),(8,t85026)])
theorem t49049_ok : checkTreeNode 12 85 10 [1,5,0,2,9,0,8,0,0,4,3] [] [] t49049 = true := by
  dsimp only [t49049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85022_ok,t85023_ok,t85024_ok,t85025_ok,t85026_ok]
  decide +kernel
def t49048 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t49048_ok : checkTreeNode 12 85 10 [1,5,9,2,0,0,8,0,0,4,3] [] [] t49048 = true := by
  decide +kernel
def t49047 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t49047_ok : checkTreeNode 12 85 10 [1,5,0,2,0,0,8,0,0,4,3] [9] [] t49047 = true := by
  decide +kernel
def t49046 : CertTree := (.branch false t85017 [(2,t85018),(4,t85019),(6,t85020),(7,t85021)])
theorem t49046_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,0,9,4,3] [] [] t49046 = true := by
  dsimp only [t49046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85017_ok,t85018_ok,t85019_ok,t85020_ok,t85021_ok]
  decide +kernel
def t49045 : CertTree := (.branch false t85012 [(2,t85013),(4,t85014),(6,t85015),(8,t85016)])
theorem t49045_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,9,0,4,3] [] [] t49045 = true := by
  dsimp only [t49045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85012_ok,t85013_ok,t85014_ok,t85015_ok,t85016_ok]
  decide +kernel
def t49044 : CertTree := (.branch false t85007 [(2,t85008),(4,t85009),(7,t85010),(8,t85011)])
theorem t49044_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,9,0,0,4,3] [] [] t49044 = true := by
  dsimp only [t49044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85007_ok,t85008_ok,t85009_ok,t85010_ok,t85011_ok]
  decide +kernel
def t49043 : CertTree := (.branch false t85002 [(2,t85003),(6,t85004),(7,t85005),(8,t85006)])
theorem t49043_ok : checkTreeNode 12 85 10 [1,5,0,2,9,8,0,0,0,4,3] [] [] t49043 = true := by
  dsimp only [t49043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85002_ok,t85003_ok,t85004_ok,t85005_ok,t85006_ok]
  decide +kernel
def t49042 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t49042_ok : checkTreeNode 12 85 10 [1,5,9,2,0,8,0,0,0,4,3] [] [] t49042 = true := by
  decide +kernel
def t49041 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t49041_ok : checkTreeNode 12 85 10 [1,5,0,2,0,8,0,0,0,4,3] [9] [] t49041 = true := by
  decide +kernel
def t25226 : CertTree := (.branch false t49053 [(2,t49054),(4,t49055),(5,t49056),(6,t49057),(8,t49058)])
theorem t25226_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,0,8,0,4,3] [] [] t25226 = true := by
  dsimp only [t25226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49053_ok,t49054_ok,t49055_ok,t49056_ok,t49057_ok,t49058_ok]
  decide +kernel
def t25225 : CertTree := (.branch false t49047 [(2,t49048),(4,t49049),(5,t49050),(7,t49051),(8,t49052)])
theorem t25225_ok : checkTreeNode 12 85 9 [1,5,0,2,0,0,8,0,0,4,3] [] [] t25225 = true := by
  dsimp only [t25225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49047_ok,t49048_ok,t49049_ok,t49050_ok,t49051_ok,t49052_ok]
  decide +kernel
def t25224 : CertTree := (.branch false t49041 [(2,t49042),(4,t49043),(6,t49044),(7,t49045),(8,t49046)])
theorem t25224_ok : checkTreeNode 12 85 9 [1,5,0,2,0,8,0,0,0,4,3] [] [] t25224 = true := by
  dsimp only [t25224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49041_ok,t49042_ok,t49043_ok,t49044_ok,t49045_ok,t49046_ok]
  decide +kernel
end Pure12L85
