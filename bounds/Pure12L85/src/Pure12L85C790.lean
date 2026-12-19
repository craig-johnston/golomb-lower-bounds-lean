import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204048 : CertTree := (.conflictDup 3 7 7 11)
theorem t204048_ok : checkTreeNode 12 85 15 [1,3,0,6,5,7,14,13,9,8,2] [] [] t204048 = true := by
  decide +kernel
def t204047 : CertTree := (.conflictDup 1 3 8 10)
theorem t204047_ok : checkTreeNode 12 85 15 [1,3,14,6,5,7,0,13,9,8,2] [] [] t204047 = true := by
  decide +kernel
def t204046 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204046_ok : checkTreeNode 12 85 15 [1,3,0,6,5,7,0,13,9,8,2] [14] [] t204046 = true := by
  decide +kernel
def t204045 : CertTree := (.conflictDup 3 7 7 10)
theorem t204045_ok : checkTreeNode 12 85 15 [1,3,0,6,5,7,13,14,9,8,2] [] [] t204045 = true := by
  decide +kernel
def t204044 : CertTree := (.conflictDup 1 3 8 10)
theorem t204044_ok : checkTreeNode 12 85 15 [1,3,14,6,5,7,13,0,9,8,2] [] [] t204044 = true := by
  decide +kernel
def t204043 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204043_ok : checkTreeNode 12 85 15 [1,3,0,6,5,7,13,0,9,8,2] [14] [] t204043 = true := by
  decide +kernel
def t204042 : CertTree := (.conflictDup 1 4 7 10)
theorem t204042_ok : checkTreeNode 12 85 15 [1,3,14,5,12,11,10,9,7,6,2] [] [] t204042 = true := by
  decide +kernel
def t204041 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t204041_ok : checkTreeNode 12 85 15 [1,3,0,5,12,11,10,9,7,6,2] [14] [] t204041 = true := by
  decide +kernel
def t192405 : CertTree := (.conflictDup 5 7 8 10)
theorem t192405_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,7,9,12,8,2] [] [] t192405 = true := by
  decide +kernel
def t192404 : CertTree := (.conflictDup 1 4 8 11)
theorem t192404_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,7,9,12,8,2] [] [] t192404 = true := by
  decide +kernel
def t192403 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192403_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,7,9,12,8,2] [13] [] t192403 = true := by
  decide +kernel
def t192402 : CertTree := (.conflictDup 3 6 8 11)
theorem t192402_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,7,9,13,8,2] [] [] t192402 = true := by
  decide +kernel
def t192401 : CertTree := (.conflictDup 1 3 6 8)
theorem t192401_ok : checkTreeNode 12 85 14 [1,3,13,6,5,12,7,9,0,8,2] [] [] t192401 = true := by
  decide +kernel
def t192400 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192400_ok : checkTreeNode 12 85 14 [1,3,0,6,5,12,7,9,0,8,2] [13] [] t192400 = true := by
  decide +kernel
def t192399 : CertTree := (.conflictDup 4 7 8 10)
theorem t192399_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,7,12,13,8,2] [] [] t192399 = true := by
  decide +kernel
def t192398 : CertTree := (.conflictDup 2 4 6 8)
theorem t192398_ok : checkTreeNode 12 85 14 [1,3,13,6,5,9,7,12,0,8,2] [] [] t192398 = true := by
  decide +kernel
def t192397 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192397_ok : checkTreeNode 12 85 14 [1,3,0,6,5,9,7,12,0,8,2] [13] [] t192397 = true := by
  decide +kernel
def t192396 : CertTree := (.conflictDup 5 7 8 11)
theorem t192396_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,7,9,8,10,2] [] [] t192396 = true := by
  decide +kernel
def t192395 : CertTree := (.conflictDup 1 5 7 10)
theorem t192395_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,7,9,8,10,2] [] [] t192395 = true := by
  decide +kernel
def t192394 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192394_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,7,9,8,10,2] [13] [] t192394 = true := by
  decide +kernel
def t192393 : CertTree := (.conflictDup 3 6 6 9)
theorem t192393_ok : checkTreeNode 12 85 14 [1,3,0,6,5,13,7,8,9,10,2] [] [] t192393 = true := by
  decide +kernel
def t192392 : CertTree := (.conflictDup 2 4 8 10)
theorem t192392_ok : checkTreeNode 12 85 14 [1,3,13,6,5,0,7,8,9,10,2] [] [] t192392 = true := by
  decide +kernel
def t192391 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t192391_ok : checkTreeNode 12 85 14 [1,3,0,6,5,0,7,8,9,10,2] [13] [] t192391 = true := by
  decide +kernel
def t192390 : CertTree := (.branch false t204046 [(2,t204047),(6,t204048)])
theorem t192390_ok : checkTreeNode 12 85 14 [1,3,0,6,5,7,0,13,9,8,2] [] [] t192390 = true := by
  dsimp only [t192390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204046_ok,t204047_ok,t204048_ok]
  decide +kernel
def t192389 : CertTree := (.branch false t204043 [(2,t204044),(7,t204045)])
theorem t192389_ok : checkTreeNode 12 85 14 [1,3,0,6,5,7,13,0,9,8,2] [] [] t192389 = true := by
  dsimp only [t192389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204043_ok,t204044_ok,t204045_ok]
  decide +kernel
def t192388 : CertTree := (.conflictDup 2 4 8 11)
theorem t192388_ok : checkTreeNode 12 85 14 [1,3,13,6,5,7,0,0,9,8,2] [] [] t192388 = true := by
  decide +kernel
def t192387 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t192387_ok : checkTreeNode 12 85 14 [1,3,0,6,5,7,0,0,9,8,2] [13] [] t192387 = true := by
  decide +kernel
def t192347 : CertTree := (.branch false t204041 [(2,t204042)])
theorem t192347_ok : checkTreeNode 12 85 14 [1,3,0,5,12,11,10,9,7,6,2] [] [] t192347 = true := by
  dsimp only [t192347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204041_ok,t204042_ok]
  decide +kernel
def t168825 : CertTree := (.conflictDup 6 8 8 11)
theorem t168825_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,7,12,9,8,2] [] [] t168825 = true := by
  decide +kernel
def t168824 : CertTree := (.conflictDup 5 7 8 11)
theorem t168824_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,7,0,9,8,2] [] [] t168824 = true := by
  decide +kernel
def t168823 : CertTree := (.dual 5 [(1,p 0x2e420e3c73143188)] [])
theorem t168823_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,7,0,9,8,2] [] [] t168823 = true := by
  decide +kernel
def t168822 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t168822_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,7,0,9,8,2] [12] [] t168822 = true := by
  decide +kernel
def t168821 : CertTree := (.branch false t192403 [(2,t192404),(5,t192405)])
theorem t168821_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,7,9,12,8,2] [] [] t168821 = true := by
  dsimp only [t168821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192403_ok,t192404_ok,t192405_ok]
  decide +kernel
def t168820 : CertTree := (.branch false t192400 [(2,t192401),(8,t192402)])
theorem t168820_ok : checkTreeNode 12 85 13 [1,3,0,6,5,12,7,9,0,8,2] [] [] t168820 = true := by
  dsimp only [t168820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192400_ok,t192401_ok,t192402_ok]
  decide +kernel
def t168819 : CertTree := (.conflictDup 0 3 6 8)
theorem t168819_ok : checkTreeNode 12 85 13 [1,3,12,6,5,0,7,9,0,8,2] [] [] t168819 = true := by
  decide +kernel
def t168818 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t168818_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,7,9,0,8,2] [12] [] t168818 = true := by
  decide +kernel
def t168817 : CertTree := (.conflictDup 3 6 8 10)
theorem t168817_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,7,0,12,8,2] [] [] t168817 = true := by
  decide +kernel
def t168816 : CertTree := (.branch false t192397 [(2,t192398),(8,t192399)])
theorem t168816_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,7,12,0,8,2] [] [] t168816 = true := by
  dsimp only [t168816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192397_ok,t192398_ok,t192399_ok]
  decide +kernel
def t168815 : CertTree := (.conflictDup 0 3 5 7)
theorem t168815_ok : checkTreeNode 12 85 13 [1,3,12,6,5,9,7,0,0,8,2] [] [] t168815 = true := by
  decide +kernel
def t168814 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t168814_ok : checkTreeNode 12 85 13 [1,3,0,6,5,9,7,0,0,8,2] [12] [] t168814 = true := by
  decide +kernel
def t168813 : CertTree := (.branch false t192394 [(2,t192395),(5,t192396)])
theorem t168813_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,7,9,8,10,2] [] [] t168813 = true := by
  dsimp only [t168813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192394_ok,t192395_ok,t192396_ok]
  decide +kernel
def t168812 : CertTree := (.branch false t192391 [(2,t192392),(5,t192393)])
theorem t168812_ok : checkTreeNode 12 85 13 [1,3,0,6,5,0,7,8,9,10,2] [] [] t168812 = true := by
  dsimp only [t168812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192391_ok,t192392_ok,t192393_ok]
  decide +kernel
def t168811 : CertTree := (.branch false t192387 [(2,t192388),(6,t192389),(7,t192390)])
theorem t168811_ok : checkTreeNode 12 85 13 [1,3,0,6,5,7,0,0,9,8,2] [] [] t168811 = true := by
  dsimp only [t168811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192387_ok,t192388_ok,t192389_ok,t192390_ok]
  decide +kernel
def t168754 : CertTree := (.advance 8 10 t192347)
theorem t168754_ok : checkTreeNode 12 85 13 [1,3,0,5,12,11,10,9,7,6,2] [] [] t168754 = true := by
  dsimp only [t168754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192347_ok]
  decide +kernel
def t168753 : CertTree := (.conflictDup 1 3 8 11)
theorem t168753_ok : checkTreeNode 12 85 13 [1,3,12,5,0,11,10,9,7,6,2] [] [] t168753 = true := by
  decide +kernel
def t168752 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168752_ok : checkTreeNode 12 85 13 [1,3,0,5,0,11,10,9,7,6,2] [12] [] t168752 = true := by
  decide +kernel
def t168751 : CertTree := (.conflictDup 4 6 7 10)
theorem t168751_ok : checkTreeNode 12 85 13 [1,3,0,5,12,10,11,9,7,6,2] [] [] t168751 = true := by
  decide +kernel
def t168750 : CertTree := (.conflictDup 1 3 8 11)
theorem t168750_ok : checkTreeNode 12 85 13 [1,3,12,5,0,10,11,9,7,6,2] [] [] t168750 = true := by
  decide +kernel
def t168749 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168749_ok : checkTreeNode 12 85 13 [1,3,0,5,0,10,11,9,7,6,2] [12] [] t168749 = true := by
  decide +kernel
def t168748 : CertTree := (.conflictDup 4 6 7 10)
theorem t168748_ok : checkTreeNode 12 85 13 [1,3,0,5,12,11,9,10,7,6,2] [] [] t168748 = true := by
  decide +kernel
def t168747 : CertTree := (.conflictDup 1 3 8 11)
theorem t168747_ok : checkTreeNode 12 85 13 [1,3,12,5,0,11,9,10,7,6,2] [] [] t168747 = true := by
  decide +kernel
def t168746 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168746_ok : checkTreeNode 12 85 13 [1,3,0,5,0,11,9,10,7,6,2] [12] [] t168746 = true := by
  decide +kernel
def t168745 : CertTree := (.conflictDup 4 6 7 10)
theorem t168745_ok : checkTreeNode 12 85 13 [1,3,0,5,11,12,9,10,7,6,2] [] [] t168745 = true := by
  decide +kernel
def t168744 : CertTree := (.conflictDup 1 3 8 11)
theorem t168744_ok : checkTreeNode 12 85 13 [1,3,12,5,11,0,9,10,7,6,2] [] [] t168744 = true := by
  decide +kernel
def t168743 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168743_ok : checkTreeNode 12 85 13 [1,3,0,5,11,0,9,10,7,6,2] [12] [] t168743 = true := by
  decide +kernel
def t168742 : CertTree := (.conflictDup 3 6 6 9)
theorem t168742_ok : checkTreeNode 12 85 13 [1,3,0,5,12,10,9,11,7,6,2] [] [] t168742 = true := by
  decide +kernel
def t168741 : CertTree := (.conflictDup 1 3 8 11)
theorem t168741_ok : checkTreeNode 12 85 13 [1,3,12,5,0,10,9,11,7,6,2] [] [] t168741 = true := by
  decide +kernel
def t168740 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168740_ok : checkTreeNode 12 85 13 [1,3,0,5,0,10,9,11,7,6,2] [12] [] t168740 = true := by
  decide +kernel
def t168739 : CertTree := (.conflictDup 5 7 7 9)
theorem t168739_ok : checkTreeNode 12 85 13 [1,3,0,5,11,10,9,12,7,6,2] [] [] t168739 = true := by
  decide +kernel
def t168738 : CertTree := (.conflictDup 1 3 8 11)
theorem t168738_ok : checkTreeNode 12 85 13 [1,3,12,5,11,10,9,0,7,6,2] [] [] t168738 = true := by
  decide +kernel
def t168737 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168737_ok : checkTreeNode 12 85 13 [1,3,0,5,11,10,9,0,7,6,2] [12] [] t168737 = true := by
  decide +kernel
def t168736 : CertTree := (.conflictDup 3 5 7 9)
theorem t168736_ok : checkTreeNode 12 85 13 [1,3,0,5,12,9,11,10,7,6,2] [] [] t168736 = true := by
  decide +kernel
def t168735 : CertTree := (.conflictDup 1 3 8 11)
theorem t168735_ok : checkTreeNode 12 85 13 [1,3,12,5,0,9,11,10,7,6,2] [] [] t168735 = true := by
  decide +kernel
def t168734 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168734_ok : checkTreeNode 12 85 13 [1,3,0,5,0,9,11,10,7,6,2] [12] [] t168734 = true := by
  decide +kernel
def t168733 : CertTree := (.conflictDup 3 6 7 11)
theorem t168733_ok : checkTreeNode 12 85 13 [1,3,0,5,12,9,10,11,7,6,2] [] [] t168733 = true := by
  decide +kernel
def t168732 : CertTree := (.conflictDup 1 3 8 11)
theorem t168732_ok : checkTreeNode 12 85 13 [1,3,12,5,0,9,10,11,7,6,2] [] [] t168732 = true := by
  decide +kernel
def t168731 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168731_ok : checkTreeNode 12 85 13 [1,3,0,5,0,9,10,11,7,6,2] [12] [] t168731 = true := by
  decide +kernel
def t168730 : CertTree := (.conflictDup 3 6 7 10)
theorem t168730_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,10,12,7,6,2] [] [] t168730 = true := by
  decide +kernel
def t168729 : CertTree := (.conflictDup 1 3 8 11)
theorem t168729_ok : checkTreeNode 12 85 13 [1,3,12,5,11,9,10,0,7,6,2] [] [] t168729 = true := by
  decide +kernel
def t168728 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168728_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,10,0,7,6,2] [12] [] t168728 = true := by
  decide +kernel
def t168727 : CertTree := (.conflictDup 5 7 7 10)
theorem t168727_ok : checkTreeNode 12 85 13 [1,3,0,5,9,12,11,10,7,6,2] [] [] t168727 = true := by
  decide +kernel
def t168726 : CertTree := (.conflictDup 1 3 8 11)
theorem t168726_ok : checkTreeNode 12 85 13 [1,3,12,5,9,0,11,10,7,6,2] [] [] t168726 = true := by
  decide +kernel
def t168725 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168725_ok : checkTreeNode 12 85 13 [1,3,0,5,9,0,11,10,7,6,2] [12] [] t168725 = true := by
  decide +kernel
def t168724 : CertTree := (.conflictDup 3 6 7 11)
theorem t168724_ok : checkTreeNode 12 85 13 [1,3,0,5,9,12,10,11,7,6,2] [] [] t168724 = true := by
  decide +kernel
def t168723 : CertTree := (.conflictDup 1 3 8 11)
theorem t168723_ok : checkTreeNode 12 85 13 [1,3,12,5,9,0,10,11,7,6,2] [] [] t168723 = true := by
  decide +kernel
def t168722 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168722_ok : checkTreeNode 12 85 13 [1,3,0,5,9,0,10,11,7,6,2] [12] [] t168722 = true := by
  decide +kernel
def t168721 : CertTree := (.conflictDup 3 6 7 10)
theorem t168721_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,10,12,7,6,2] [] [] t168721 = true := by
  decide +kernel
def t168720 : CertTree := (.conflictDup 1 3 8 11)
theorem t168720_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,10,0,7,6,2] [] [] t168720 = true := by
  decide +kernel
def t168719 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168719_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,10,0,7,6,2] [12] [] t168719 = true := by
  decide +kernel
def t168718 : CertTree := (.conflictDup 4 6 7 9)
theorem t168718_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,11,12,7,6,2] [] [] t168718 = true := by
  decide +kernel
def t168717 : CertTree := (.conflictDup 1 3 8 11)
theorem t168717_ok : checkTreeNode 12 85 13 [1,3,12,5,9,10,11,0,7,6,2] [] [] t168717 = true := by
  decide +kernel
def t168716 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t168716_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,11,0,7,6,2] [12] [] t168716 = true := by
  decide +kernel
def t168715 : CertTree := (.conflictDup 3 5 8 11)
theorem t168715_ok : checkTreeNode 12 85 13 [1,3,0,5,12,10,11,7,9,6,2] [] [] t168715 = true := by
  decide +kernel
def t168714 : CertTree := (.conflictDup 2 4 8 11)
theorem t168714_ok : checkTreeNode 12 85 13 [1,3,12,5,0,10,11,7,9,6,2] [] [] t168714 = true := by
  decide +kernel
def t168713 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t168713_ok : checkTreeNode 12 85 13 [1,3,0,5,0,10,11,7,9,6,2] [12] [] t168713 = true := by
  decide +kernel
def t168712 : CertTree := (.conflictDup 3 6 6 9)
theorem t168712_ok : checkTreeNode 12 85 13 [1,3,0,5,10,12,9,7,11,6,2] [] [] t168712 = true := by
  decide +kernel
def t168711 : CertTree := (.conflictDup 2 4 8 10)
theorem t168711_ok : checkTreeNode 12 85 13 [1,3,12,5,10,0,9,7,11,6,2] [] [] t168711 = true := by
  decide +kernel
def t168710 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t168710_ok : checkTreeNode 12 85 13 [1,3,0,5,10,0,9,7,11,6,2] [12] [] t168710 = true := by
  decide +kernel
def t168709 : CertTree := (.conflictDup 5 7 8 11)
theorem t168709_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,9,7,12,6,2] [] [] t168709 = true := by
  decide +kernel
def t168708 : CertTree := (.conflictDup 0 3 6 8)
theorem t168708_ok : checkTreeNode 12 85 13 [1,3,12,5,10,11,9,7,0,6,2] [] [] t168708 = true := by
  decide +kernel
def t168707 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168707_ok : checkTreeNode 12 85 13 [1,3,0,5,10,11,9,7,0,6,2] [12] [] t168707 = true := by
  decide +kernel
def t168706 : CertTree := (.conflictDup 4 6 8 11)
theorem t168706_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,10,7,12,6,2] [] [] t168706 = true := by
  decide +kernel
def t168705 : CertTree := (.conflictDup 2 4 6 8)
theorem t168705_ok : checkTreeNode 12 85 13 [1,3,12,5,11,9,10,7,0,6,2] [] [] t168705 = true := by
  decide +kernel
def t168704 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168704_ok : checkTreeNode 12 85 13 [1,3,0,5,11,9,10,7,0,6,2] [12] [] t168704 = true := by
  decide +kernel
def t168703 : CertTree := (.conflictDup 5 7 8 11)
theorem t168703_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,11,7,12,6,2] [] [] t168703 = true := by
  decide +kernel
def t168702 : CertTree := (.conflictDup 2 5 5 8)
theorem t168702_ok : checkTreeNode 12 85 13 [1,3,12,5,10,9,11,7,0,6,2] [] [] t168702 = true := by
  decide +kernel
def t168701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168701_ok : checkTreeNode 12 85 13 [1,3,0,5,10,9,11,7,0,6,2] [12] [] t168701 = true := by
  decide +kernel
def t168700 : CertTree := (.conflictDup 4 6 8 11)
theorem t168700_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,10,7,12,6,2] [] [] t168700 = true := by
  decide +kernel
def t168699 : CertTree := (.conflictDup 2 4 6 8)
theorem t168699_ok : checkTreeNode 12 85 13 [1,3,12,5,9,11,10,7,0,6,2] [] [] t168699 = true := by
  decide +kernel
def t168698 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168698_ok : checkTreeNode 12 85 13 [1,3,0,5,9,11,10,7,0,6,2] [12] [] t168698 = true := by
  decide +kernel
def t168697 : CertTree := (.conflictDup 6 8 8 10)
theorem t168697_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,11,7,12,6,2] [] [] t168697 = true := by
  decide +kernel
def t168696 : CertTree := (.conflictDup 0 4 5 7)
theorem t168696_ok : checkTreeNode 12 85 13 [1,3,12,5,9,10,11,7,0,6,2] [] [] t168696 = true := by
  decide +kernel
def t168695 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t168695_ok : checkTreeNode 12 85 13 [1,3,0,5,9,10,11,7,0,6,2] [12] [] t168695 = true := by
  decide +kernel
def t133463 : CertTree := (.branch false t168822 [(2,t168823),(5,t168824),(7,t168825)])
theorem t133463_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,7,0,9,8,2] [] [] t133463 = true := by
  dsimp only [t133463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168822_ok,t168823_ok,t168824_ok,t168825_ok]
  decide +kernel
def t133462 : CertTree := (.branch false t168818 [(2,t168819),(5,t168820),(8,t168821)])
theorem t133462_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,7,9,0,8,2] [] [] t133462 = true := by
  dsimp only [t133462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168818_ok,t168819_ok,t168820_ok,t168821_ok]
  decide +kernel
def t133461 : CertTree := (.branch false t168814 [(2,t168815),(7,t168816),(8,t168817)])
theorem t133461_ok : checkTreeNode 12 85 12 [1,3,0,6,5,9,7,0,0,8,2] [] [] t133461 = true := by
  dsimp only [t133461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168814_ok,t168815_ok,t168816_ok,t168817_ok]
  decide +kernel
def t133460 : CertTree := (.advance 9 11 t168813)
theorem t133460_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,7,9,8,10,2] [] [] t133460 = true := by
  dsimp only [t133460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168813_ok]
  decide +kernel
def t133459 : CertTree := (.advance 9 11 t168812)
theorem t133459_ok : checkTreeNode 12 85 12 [1,3,0,6,5,0,7,8,9,10,2] [] [] t133459 = true := by
  dsimp only [t133459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168812_ok]
  decide +kernel
def t133458 : CertTree := (.advance 4 6 t168811)
theorem t133458_ok : checkTreeNode 12 85 12 [1,3,0,6,5,7,0,0,9,8,2] [] [] t133458 = true := by
  dsimp only [t133458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168811_ok]
  decide +kernel
def t133427 : CertTree := (.branch false t168752 [(2,t168753),(4,t168754)])
theorem t133427_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,10,9,7,6,2] [] [] t133427 = true := by
  dsimp only [t133427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168752_ok,t168753_ok,t168754_ok]
  decide +kernel
def t133426 : CertTree := (.conflictDup 3 5 7 9)
theorem t133426_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,10,9,7,6,2] [] [] t133426 = true := by
  decide +kernel
def t133425 : CertTree := (.conflictDup 0 3 8 11)
theorem t133425_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,10,9,7,6,2] [] [] t133425 = true := by
  decide +kernel
def t133424 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133424_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,10,9,7,6,2] [11] [] t133424 = true := by
  decide +kernel
def t133423 : CertTree := (.branch false t168749 [(2,t168750),(4,t168751)])
theorem t133423_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,11,9,7,6,2] [] [] t133423 = true := by
  dsimp only [t133423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168749_ok,t168750_ok,t168751_ok]
  decide +kernel
def t133422 : CertTree := (.conflictDup 3 5 7 9)
theorem t133422_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,0,9,7,6,2] [] [] t133422 = true := by
  decide +kernel
def t133421 : CertTree := (.conflictDup 0 3 8 11)
theorem t133421_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,0,9,7,6,2] [] [] t133421 = true := by
  decide +kernel
def t133420 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133420_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,0,9,7,6,2] [11] [] t133420 = true := by
  decide +kernel
def t133419 : CertTree := (.branch false t168746 [(2,t168747),(4,t168748)])
theorem t133419_ok : checkTreeNode 12 85 12 [1,3,0,5,0,11,9,10,7,6,2] [] [] t133419 = true := by
  dsimp only [t133419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168746_ok,t168747_ok,t168748_ok]
  decide +kernel
def t133418 : CertTree := (.branch false t168743 [(2,t168744),(5,t168745)])
theorem t133418_ok : checkTreeNode 12 85 12 [1,3,0,5,11,0,9,10,7,6,2] [] [] t133418 = true := by
  dsimp only [t133418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168743_ok,t168744_ok,t168745_ok]
  decide +kernel
def t133417 : CertTree := (.conflictDup 0 3 8 11)
theorem t133417_ok : checkTreeNode 12 85 12 [1,3,11,5,0,0,9,10,7,6,2] [] [] t133417 = true := by
  decide +kernel
def t133416 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t133416_ok : checkTreeNode 12 85 12 [1,3,0,5,0,0,9,10,7,6,2] [11] [] t133416 = true := by
  decide +kernel
def t133415 : CertTree := (.branch false t168740 [(2,t168741),(4,t168742)])
theorem t133415_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,9,11,7,6,2] [] [] t133415 = true := by
  dsimp only [t133415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168740_ok,t168741_ok,t168742_ok]
  decide +kernel
def t133414 : CertTree := (.branch false t168737 [(2,t168738),(7,t168739)])
theorem t133414_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,9,0,7,6,2] [] [] t133414 = true := by
  dsimp only [t133414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168737_ok,t168738_ok,t168739_ok]
  decide +kernel
def t133413 : CertTree := (.conflictDup 0 3 8 11)
theorem t133413_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,9,0,7,6,2] [] [] t133413 = true := by
  decide +kernel
def t133412 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133412_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,9,0,7,6,2] [11] [] t133412 = true := by
  decide +kernel
def t133411 : CertTree := (.branch false t168734 [(2,t168735),(4,t168736)])
theorem t133411_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,11,10,7,6,2] [] [] t133411 = true := by
  dsimp only [t133411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168734_ok,t168735_ok,t168736_ok]
  decide +kernel
def t133410 : CertTree := (.conflictDup 3 6 7 11)
theorem t133410_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,0,10,7,6,2] [] [] t133410 = true := by
  decide +kernel
def t133409 : CertTree := (.conflictDup 0 3 8 11)
theorem t133409_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,0,10,7,6,2] [] [] t133409 = true := by
  decide +kernel
def t133408 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133408_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,0,10,7,6,2] [11] [] t133408 = true := by
  decide +kernel
def t133407 : CertTree := (.branch false t168731 [(2,t168732),(4,t168733)])
theorem t133407_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,10,11,7,6,2] [] [] t133407 = true := by
  dsimp only [t133407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168731_ok,t168732_ok,t168733_ok]
  decide +kernel
def t133406 : CertTree := (.branch false t168728 [(2,t168729),(7,t168730)])
theorem t133406_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,10,0,7,6,2] [] [] t133406 = true := by
  dsimp only [t133406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168728_ok,t168729_ok,t168730_ok]
  decide +kernel
def t133405 : CertTree := (.conflictDup 0 3 8 11)
theorem t133405_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,10,0,7,6,2] [] [] t133405 = true := by
  decide +kernel
def t133404 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t133404_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,10,0,7,6,2] [11] [] t133404 = true := by
  decide +kernel
def t133403 : CertTree := (.branch false t168725 [(2,t168726),(5,t168727)])
theorem t133403_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,11,10,7,6,2] [] [] t133403 = true := by
  dsimp only [t133403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168725_ok,t168726_ok,t168727_ok]
  decide +kernel
def t133402 : CertTree := (.conflictDup 3 6 7 11)
theorem t133402_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,0,10,7,6,2] [] [] t133402 = true := by
  decide +kernel
def t133401 : CertTree := (.conflictDup 0 3 8 11)
theorem t133401_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,0,10,7,6,2] [] [] t133401 = true := by
  decide +kernel
def t133400 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133400_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,0,10,7,6,2] [11] [] t133400 = true := by
  decide +kernel
def t133399 : CertTree := (.branch false t168722 [(2,t168723),(5,t168724)])
theorem t133399_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,10,11,7,6,2] [] [] t133399 = true := by
  dsimp only [t133399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168722_ok,t168723_ok,t168724_ok]
  decide +kernel
def t133398 : CertTree := (.branch false t168719 [(2,t168720),(7,t168721)])
theorem t133398_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,10,0,7,6,2] [] [] t133398 = true := by
  dsimp only [t133398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168719_ok,t168720_ok,t168721_ok]
  decide +kernel
def t133397 : CertTree := (.conflictDup 0 3 8 11)
theorem t133397_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,10,0,7,6,2] [] [] t133397 = true := by
  decide +kernel
def t133396 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133396_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,10,0,7,6,2] [11] [] t133396 = true := by
  decide +kernel
def t133395 : CertTree := (.conflictDup 3 6 7 10)
theorem t133395_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,0,11,7,6,2] [] [] t133395 = true := by
  decide +kernel
def t133394 : CertTree := (.branch false t168716 [(2,t168717),(7,t168718)])
theorem t133394_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,11,0,7,6,2] [] [] t133394 = true := by
  dsimp only [t133394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168716_ok,t168717_ok,t168718_ok]
  decide +kernel
def t133393 : CertTree := (.conflictDup 0 3 8 11)
theorem t133393_ok : checkTreeNode 12 85 12 [1,3,11,5,9,10,0,0,7,6,2] [] [] t133393 = true := by
  decide +kernel
def t133392 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t133392_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,0,0,7,6,2] [11] [] t133392 = true := by
  decide +kernel
def t133391 : CertTree := (.branch false t168713 [(2,t168714),(4,t168715)])
theorem t133391_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,11,7,9,6,2] [] [] t133391 = true := by
  dsimp only [t133391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168713_ok,t168714_ok,t168715_ok]
  decide +kernel
def t133390 : CertTree := (.conflictDup 3 5 7 9)
theorem t133390_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,0,7,9,6,2] [] [] t133390 = true := by
  decide +kernel
def t133389 : CertTree := (.conflictDup 0 3 8 10)
theorem t133389_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,0,7,9,6,2] [] [] t133389 = true := by
  decide +kernel
def t133388 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133388_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,0,7,9,6,2] [11] [] t133388 = true := by
  decide +kernel
def t133387 : CertTree := (.conflictDup 5 7 8 11)
theorem t133387_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,9,7,11,6,2] [] [] t133387 = true := by
  decide +kernel
def t133386 : CertTree := (.conflictDup 3 5 6 8)
theorem t133386_ok : checkTreeNode 12 85 12 [1,3,0,5,11,10,9,7,0,6,2] [] [] t133386 = true := by
  decide +kernel
def t133385 : CertTree := (.conflictDup 2 4 6 8)
theorem t133385_ok : checkTreeNode 12 85 12 [1,3,11,5,0,10,9,7,0,6,2] [] [] t133385 = true := by
  decide +kernel
def t133384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133384_ok : checkTreeNode 12 85 12 [1,3,0,5,0,10,9,7,0,6,2] [11] [] t133384 = true := by
  decide +kernel
def t133383 : CertTree := (.branch false t168710 [(2,t168711),(5,t168712)])
theorem t133383_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,9,7,11,6,2] [] [] t133383 = true := by
  dsimp only [t133383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168710_ok,t168711_ok,t168712_ok]
  decide +kernel
def t133382 : CertTree := (.branch false t168707 [(2,t168708),(8,t168709)])
theorem t133382_ok : checkTreeNode 12 85 12 [1,3,0,5,10,11,9,7,0,6,2] [] [] t133382 = true := by
  dsimp only [t133382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168707_ok,t168708_ok,t168709_ok]
  decide +kernel
def t133381 : CertTree := (.conflictDup 2 4 6 8)
theorem t133381_ok : checkTreeNode 12 85 12 [1,3,11,5,10,0,9,7,0,6,2] [] [] t133381 = true := by
  decide +kernel
def t133380 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133380_ok : checkTreeNode 12 85 12 [1,3,0,5,10,0,9,7,0,6,2] [11] [] t133380 = true := by
  decide +kernel
def t133379 : CertTree := (.conflictDup 6 8 8 11)
theorem t133379_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,11,7,10,6,2] [] [] t133379 = true := by
  decide +kernel
def t133378 : CertTree := (.conflictDup 3 5 8 10)
theorem t133378_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,0,7,10,6,2] [] [] t133378 = true := by
  decide +kernel
def t133377 : CertTree := (.conflictDup 2 4 8 10)
theorem t133377_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,0,7,10,6,2] [] [] t133377 = true := by
  decide +kernel
def t133376 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t133376_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,0,7,10,6,2] [11] [] t133376 = true := by
  decide +kernel
def t133375 : CertTree := (.conflictDup 5 7 8 11)
theorem t133375_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,10,7,11,6,2] [] [] t133375 = true := by
  decide +kernel
def t133374 : CertTree := (.branch false t168704 [(2,t168705),(8,t168706)])
theorem t133374_ok : checkTreeNode 12 85 12 [1,3,0,5,11,9,10,7,0,6,2] [] [] t133374 = true := by
  dsimp only [t133374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168704_ok,t168705_ok,t168706_ok]
  decide +kernel
def t133373 : CertTree := (.conflictDup 1 4 5 7)
theorem t133373_ok : checkTreeNode 12 85 12 [1,3,11,5,0,9,10,7,0,6,2] [] [] t133373 = true := by
  decide +kernel
def t133372 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t133372_ok : checkTreeNode 12 85 12 [1,3,0,5,0,9,10,7,0,6,2] [11] [] t133372 = true := by
  decide +kernel
def t133371 : CertTree := (.conflictDup 4 6 8 11)
theorem t133371_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,0,7,11,6,2] [] [] t133371 = true := by
  decide +kernel
def t133370 : CertTree := (.branch false t168701 [(2,t168702),(8,t168703)])
theorem t133370_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,11,7,0,6,2] [] [] t133370 = true := by
  dsimp only [t133370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168701_ok,t168702_ok,t168703_ok]
  decide +kernel
def t133369 : CertTree := (.conflictDup 1 4 4 6)
theorem t133369_ok : checkTreeNode 12 85 12 [1,3,11,5,10,9,0,7,0,6,2] [] [] t133369 = true := by
  decide +kernel
def t133368 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133368_ok : checkTreeNode 12 85 12 [1,3,0,5,10,9,0,7,0,6,2] [11] [] t133368 = true := by
  decide +kernel
def t133367 : CertTree := (.conflictDup 0 4 8 11)
theorem t133367_ok : checkTreeNode 12 85 12 [1,3,10,5,0,9,0,7,11,6,2] [] [] t133367 = true := by
  decide +kernel
def t133366 : CertTree := (.conflictDup 1 4 6 8)
theorem t133366_ok : checkTreeNode 12 85 12 [1,3,10,5,0,9,11,7,0,6,2] [] [] t133366 = true := by
  decide +kernel
def t133365 : CertTree := (.dual 6 [(1,p 0x2e5a5044839839ca)] [])
theorem t133365_ok : checkTreeNode 12 85 12 [1,3,10,5,11,9,0,7,0,6,2] [] [] t133365 = true := by
  decide +kernel
def t133364 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t133364_ok : checkTreeNode 12 85 12 [1,3,10,5,0,9,0,7,0,6,2] [11] [] t133364 = true := by
  decide +kernel
def t133363 : CertTree := (.conflictDup 6 8 8 11)
theorem t133363_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,11,7,10,6,2] [] [] t133363 = true := by
  decide +kernel
def t133362 : CertTree := (.conflictDup 3 6 7 11)
theorem t133362_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,0,7,10,6,2] [] [] t133362 = true := by
  decide +kernel
def t133361 : CertTree := (.conflictDup 2 4 8 10)
theorem t133361_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,0,7,10,6,2] [] [] t133361 = true := by
  decide +kernel
def t133360 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133360_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,0,7,10,6,2] [11] [] t133360 = true := by
  decide +kernel
def t133359 : CertTree := (.conflictDup 6 8 8 10)
theorem t133359_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,10,7,11,6,2] [] [] t133359 = true := by
  decide +kernel
def t133358 : CertTree := (.branch false t168698 [(2,t168699),(8,t168700)])
theorem t133358_ok : checkTreeNode 12 85 12 [1,3,0,5,9,11,10,7,0,6,2] [] [] t133358 = true := by
  dsimp only [t133358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168698_ok,t168699_ok,t168700_ok]
  decide +kernel
def t133357 : CertTree := (.conflictDup 1 3 3 5)
theorem t133357_ok : checkTreeNode 12 85 12 [1,3,11,5,9,0,10,7,0,6,2] [] [] t133357 = true := by
  decide +kernel
def t133356 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t133356_ok : checkTreeNode 12 85 12 [1,3,0,5,9,0,10,7,0,6,2] [11] [] t133356 = true := by
  decide +kernel
def t133355 : CertTree := (.conflictDup 4 6 8 11)
theorem t133355_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,0,7,11,6,2] [] [] t133355 = true := by
  decide +kernel
def t133354 : CertTree := (.branch false t168695 [(2,t168696),(8,t168697)])
theorem t133354_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,11,7,0,6,2] [] [] t133354 = true := by
  dsimp only [t133354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t168695_ok,t168696_ok,t168697_ok]
  decide +kernel
def t133353 : CertTree := (.conflictDup 1 4 4 6)
theorem t133353_ok : checkTreeNode 12 85 12 [1,3,11,5,9,10,0,7,0,6,2] [] [] t133353 = true := by
  decide +kernel
def t133352 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133352_ok : checkTreeNode 12 85 12 [1,3,0,5,9,10,0,7,0,6,2] [11] [] t133352 = true := by
  decide +kernel
def t94978 : CertTree := (.advance 3 5 t133463)
theorem t94978_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,7,0,9,8,2] [] [] t94978 = true := by
  dsimp only [t94978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133463_ok]
  decide +kernel
def t94977 : CertTree := (.advance 3 5 t133462)
theorem t94977_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,7,9,0,8,2] [] [] t94977 = true := by
  dsimp only [t94977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133462_ok]
  decide +kernel
def t94976 : CertTree := (.advance 3 5 t133461)
theorem t94976_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,7,0,0,8,2] [] [] t94976 = true := by
  dsimp only [t94976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133461_ok]
  decide +kernel
def t94975 : CertTree := (.advance 3 5 t133460)
theorem t94975_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,7,9,8,10,2] [] [] t94975 = true := by
  dsimp only [t94975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133460_ok]
  decide +kernel
def t94974 : CertTree := (.conflictDup 5 7 7 9)
theorem t94974_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,7,9,8,0,2] [] [] t94974 = true := by
  decide +kernel
def t94973 : CertTree := (.conflictDup 1 5 6 9)
theorem t94973_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,7,9,8,0,2] [] [] t94973 = true := by
  decide +kernel
def t94972 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94972_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,7,9,8,0,2] [10] [] t94972 = true := by
  decide +kernel
def t94971 : CertTree := (.conflictDup 3 6 8 11)
theorem t94971_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,7,0,8,10,2] [] [] t94971 = true := by
  decide +kernel
def t94970 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t94970_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,7,10,8,0,2] [] [] t94970 = true := by
  decide +kernel
def t94969 : CertTree := (.conflictDup 2 4 5 7)
theorem t94969_ok : checkTreeNode 12 85 11 [1,3,10,6,5,9,7,0,8,0,2] [] [] t94969 = true := by
  decide +kernel
def t94968 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94968_ok : checkTreeNode 12 85 11 [1,3,0,6,5,9,7,0,8,0,2] [10] [] t94968 = true := by
  decide +kernel
def t94967 : CertTree := (.advance 3 5 t133459)
theorem t94967_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,7,8,9,10,2] [] [] t94967 = true := by
  dsimp only [t94967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133459_ok]
  decide +kernel
def t94966 : CertTree := (.conflictDup 5 7 7 9)
theorem t94966_ok : checkTreeNode 12 85 11 [1,3,0,6,5,10,7,8,9,0,2] [] [] t94966 = true := by
  decide +kernel
def t94965 : CertTree := (.conflictDup 1 5 6 9)
theorem t94965_ok : checkTreeNode 12 85 11 [1,3,10,6,5,0,7,8,9,0,2] [] [] t94965 = true := by
  decide +kernel
def t94964 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t94964_ok : checkTreeNode 12 85 11 [1,3,0,6,5,0,7,8,9,0,2] [10] [] t94964 = true := by
  decide +kernel
def t94963 : CertTree := (.conflictDup 3 6 8 10)
theorem t94963_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,7,0,9,10,2] [] [] t94963 = true := by
  decide +kernel
def t94962 : CertTree := (.conflictDup 3 6 7 9)
theorem t94962_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,7,10,9,0,2] [] [] t94962 = true := by
  decide +kernel
def t94961 : CertTree := (.conflictDup 0 4 4 7)
theorem t94961_ok : checkTreeNode 12 85 11 [1,3,10,6,5,8,7,0,9,0,2] [] [] t94961 = true := by
  decide +kernel
def t94960 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94960_ok : checkTreeNode 12 85 11 [1,3,0,6,5,8,7,0,9,0,2] [10] [] t94960 = true := by
  decide +kernel
def t94959 : CertTree := (.advance 3 5 t133458)
theorem t94959_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,0,0,9,8,2] [] [] t94959 = true := by
  dsimp only [t94959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133458_ok]
  decide +kernel
def t94958 : CertTree := (.conflictDup 4 6 9 11)
theorem t94958_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,0,9,8,10,2] [] [] t94958 = true := by
  decide +kernel
def t94957 : CertTree := (.conflictDup 5 7 7 9)
theorem t94957_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,10,9,8,0,2] [] [] t94957 = true := by
  decide +kernel
def t94956 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t94956_ok : checkTreeNode 12 85 11 [1,3,10,6,5,7,0,9,8,0,2] [] [] t94956 = true := by
  decide +kernel
def t94955 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94955_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,0,9,8,0,2] [10] [] t94955 = true := by
  decide +kernel
def t94954 : CertTree := (.conflictDup 4 6 9 11)
theorem t94954_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,9,0,8,10,2] [] [] t94954 = true := by
  decide +kernel
def t94953 : CertTree := (.conflictDup 3 6 7 9)
theorem t94953_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,9,10,8,0,2] [] [] t94953 = true := by
  decide +kernel
def t94952 : CertTree := (.conflictDup 2 4 5 7)
theorem t94952_ok : checkTreeNode 12 85 11 [1,3,10,6,5,7,9,0,8,0,2] [] [] t94952 = true := by
  decide +kernel
def t94951 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94951_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,9,0,8,0,2] [10] [] t94951 = true := by
  decide +kernel
def t94950 : CertTree := (.conflictDup 4 6 9 11)
theorem t94950_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,0,8,9,10,2] [] [] t94950 = true := by
  decide +kernel
def t94949 : CertTree := (.conflictDup 5 7 7 9)
theorem t94949_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,10,8,9,0,2] [] [] t94949 = true := by
  decide +kernel
def t94948 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t94948_ok : checkTreeNode 12 85 11 [1,3,10,6,5,7,0,8,9,0,2] [] [] t94948 = true := by
  decide +kernel
def t94947 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t94947_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,0,8,9,0,2] [10] [] t94947 = true := by
  decide +kernel
def t94946 : CertTree := (.conflictDup 4 6 9 11)
theorem t94946_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,8,0,9,10,2] [] [] t94946 = true := by
  decide +kernel
def t94945 : CertTree := (.conflictDup 3 6 6 8)
theorem t94945_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,8,10,9,0,2] [] [] t94945 = true := by
  decide +kernel
def t94944 : CertTree := (.conflictDup 0 4 4 7)
theorem t94944_ok : checkTreeNode 12 85 11 [1,3,10,6,5,7,8,0,9,0,2] [] [] t94944 = true := by
  decide +kernel
def t94943 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t94943_ok : checkTreeNode 12 85 11 [1,3,0,6,5,7,8,0,9,0,2] [10] [] t94943 = true := by
  decide +kernel
def t94936 : CertTree := (.branch false t133424 [(2,t133425),(4,t133426),(5,t133427)])
theorem t94936_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,10,9,7,6,2] [] [] t94936 = true := by
  dsimp only [t94936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133424_ok,t133425_ok,t133426_ok,t133427_ok]
  decide +kernel
def t94935 : CertTree := (.branch false t133420 [(2,t133421),(4,t133422),(6,t133423)])
theorem t94935_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,0,9,7,6,2] [] [] t94935 = true := by
  dsimp only [t94935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133420_ok,t133421_ok,t133422_ok,t133423_ok]
  decide +kernel
def t94934 : CertTree := (.conflictDup 3 5 8 11)
theorem t94934_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,0,9,7,6,2] [] [] t94934 = true := by
  decide +kernel
def t94933 : CertTree := (.conflictDup 2 4 8 11)
theorem t94933_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,0,9,7,6,2] [] [] t94933 = true := by
  decide +kernel
def t94932 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t94932_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,0,9,7,6,2] [10] [] t94932 = true := by
  decide +kernel
def t94931 : CertTree := (.branch false t133416 [(2,t133417),(4,t133418),(5,t133419)])
theorem t94931_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,9,10,7,6,2] [] [] t94931 = true := by
  dsimp only [t94931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133416_ok,t133417_ok,t133418_ok,t133419_ok]
  decide +kernel
def t94930 : CertTree := (.branch false t133412 [(2,t133413),(4,t133414),(7,t133415)])
theorem t94930_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,9,0,7,6,2] [] [] t94930 = true := by
  dsimp only [t94930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133412_ok,t133413_ok,t133414_ok,t133415_ok]
  decide +kernel
def t94929 : CertTree := (.conflictDup 3 5 8 11)
theorem t94929_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,9,0,7,6,2] [] [] t94929 = true := by
  decide +kernel
def t94928 : CertTree := (.conflictDup 2 4 8 11)
theorem t94928_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,9,0,7,6,2] [] [] t94928 = true := by
  decide +kernel
def t94927 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t94927_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,9,0,7,6,2] [10] [] t94927 = true := by
  decide +kernel
def t94926 : CertTree := (.branch false t133408 [(2,t133409),(4,t133410),(6,t133411)])
theorem t94926_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,10,7,6,2] [] [] t94926 = true := by
  dsimp only [t94926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133408_ok,t133409_ok,t133410_ok,t133411_ok]
  decide +kernel
def t94925 : CertTree := (.branch false t133404 [(2,t133405),(4,t133406),(7,t133407)])
theorem t94925_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,10,0,7,6,2] [] [] t94925 = true := by
  dsimp only [t94925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133404_ok,t133405_ok,t133406_ok,t133407_ok]
  decide +kernel
def t94924 : CertTree := (.conflictDup 3 5 8 11)
theorem t94924_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,0,0,7,6,2] [] [] t94924 = true := by
  decide +kernel
def t94923 : CertTree := (.conflictDup 2 4 8 11)
theorem t94923_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,0,0,7,6,2] [] [] t94923 = true := by
  decide +kernel
def t94922 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t94922_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,0,7,6,2] [10] [] t94922 = true := by
  decide +kernel
def t94921 : CertTree := (.branch false t133400 [(2,t133401),(5,t133402),(6,t133403)])
theorem t94921_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,10,7,6,2] [] [] t94921 = true := by
  dsimp only [t94921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133400_ok,t133401_ok,t133402_ok,t133403_ok]
  decide +kernel
def t94920 : CertTree := (.branch false t133396 [(2,t133397),(5,t133398),(7,t133399)])
theorem t94920_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,10,0,7,6,2] [] [] t94920 = true := by
  dsimp only [t94920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133396_ok,t133397_ok,t133398_ok,t133399_ok]
  decide +kernel
def t94919 : CertTree := (.branch false t133392 [(2,t133393),(6,t133394),(7,t133395)])
theorem t94919_ok : checkTreeNode 12 85 11 [1,3,0,5,9,10,0,0,7,6,2] [] [] t94919 = true := by
  dsimp only [t94919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133392_ok,t133393_ok,t133394_ok,t133395_ok]
  decide +kernel
def t94918 : CertTree := (.conflictDup 2 4 8 11)
theorem t94918_ok : checkTreeNode 12 85 11 [1,3,10,5,9,0,0,0,7,6,2] [] [] t94918 = true := by
  decide +kernel
def t94917 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t94917_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,0,7,6,2] [10] [] t94917 = true := by
  decide +kernel
def t94916 : CertTree := (.conflictDup 6 8 8 11)
theorem t94916_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,10,7,9,6,2] [] [] t94916 = true := by
  decide +kernel
def t94915 : CertTree := (.branch false t133388 [(2,t133389),(4,t133390),(6,t133391)])
theorem t94915_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,0,7,9,6,2] [] [] t94915 = true := by
  dsimp only [t94915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133388_ok,t133389_ok,t133390_ok,t133391_ok]
  decide +kernel
def t94914 : CertTree := (.conflictDup 3 5 8 10)
theorem t94914_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,0,7,9,6,2] [] [] t94914 = true := by
  decide +kernel
def t94913 : CertTree := (.conflictDup 2 4 8 10)
theorem t94913_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,0,7,9,6,2] [] [] t94913 = true := by
  decide +kernel
def t94912 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t94912_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,0,7,9,6,2] [10] [] t94912 = true := by
  decide +kernel
def t94911 : CertTree := (.conflictDup 6 8 8 10)
theorem t94911_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,9,7,10,6,2] [] [] t94911 = true := by
  decide +kernel
def t94910 : CertTree := (.branch false t133384 [(2,t133385),(4,t133386),(8,t133387)])
theorem t94910_ok : checkTreeNode 12 85 11 [1,3,0,5,0,10,9,7,0,6,2] [] [] t94910 = true := by
  dsimp only [t94910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133384_ok,t133385_ok,t133386_ok,t133387_ok]
  decide +kernel
def t94909 : CertTree := (.branch false t133380 [(2,t133381),(5,t133382),(8,t133383)])
theorem t94909_ok : checkTreeNode 12 85 11 [1,3,0,5,10,0,9,7,0,6,2] [] [] t94909 = true := by
  dsimp only [t94909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133380_ok,t133381_ok,t133382_ok,t133383_ok]
  decide +kernel
def t94908 : CertTree := (.dual 5 [(1,p 0x5c94a079a2948),(1,p 0x94a46962948)] [])
theorem t94908_ok : checkTreeNode 12 85 11 [1,3,10,5,0,0,9,7,0,6,2] [] [] t94908 = true := by
  decide +kernel
def t94907 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t94907_ok : checkTreeNode 12 85 11 [1,3,0,5,0,0,9,7,0,6,2] [10] [] t94907 = true := by
  decide +kernel
def t94906 : CertTree := (.branch false t133376 [(2,t133377),(4,t133378),(6,t133379)])
theorem t94906_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,7,10,6,2] [] [] t94906 = true := by
  dsimp only [t94906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133376_ok,t133377_ok,t133378_ok,t133379_ok]
  decide +kernel
def t94905 : CertTree := (.branch false t133372 [(2,t133373),(4,t133374),(8,t133375)])
theorem t94905_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,10,7,0,6,2] [] [] t94905 = true := by
  dsimp only [t94905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133372_ok,t133373_ok,t133374_ok,t133375_ok]
  decide +kernel
def t94904 : CertTree := (.branch false t133368 [(2,t133369),(6,t133370),(8,t133371)])
theorem t94904_ok : checkTreeNode 12 85 11 [1,3,0,5,10,9,0,7,0,6,2] [] [] t94904 = true := by
  dsimp only [t94904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133368_ok,t133369_ok,t133370_ok,t133371_ok]
  decide +kernel
def t94903 : CertTree := (.branch false t133364 [(4,t133365),(6,t133366),(8,t133367)])
theorem t94903_ok : checkTreeNode 12 85 11 [1,3,10,5,0,9,0,7,0,6,2] [] [] t94903 = true := by
  dsimp only [t94903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133364_ok,t133365_ok,t133366_ok,t133367_ok]
  decide +kernel
def t94902 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94902_ok : checkTreeNode 12 85 11 [1,3,0,5,0,9,0,7,0,6,2] [10] [] t94902 = true := by
  decide +kernel
def t94901 : CertTree := (.branch false t133360 [(2,t133361),(5,t133362),(6,t133363)])
theorem t94901_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,7,10,6,2] [] [] t94901 = true := by
  dsimp only [t94901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133360_ok,t133361_ok,t133362_ok,t133363_ok]
  decide +kernel
def t94900 : CertTree := (.branch false t133356 [(2,t133357),(5,t133358),(8,t133359)])
theorem t94900_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,10,7,0,6,2] [] [] t94900 = true := by
  dsimp only [t94900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133356_ok,t133357_ok,t133358_ok,t133359_ok]
  decide +kernel
def t94899 : CertTree := (.branch false t133352 [(2,t133353),(6,t133354),(8,t133355)])
theorem t94899_ok : checkTreeNode 12 85 11 [1,3,0,5,9,10,0,7,0,6,2] [] [] t94899 = true := by
  dsimp only [t94899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133352_ok,t133353_ok,t133354_ok,t133355_ok]
  decide +kernel
def t94898 : CertTree := (.conflictDup 0 3 3 5)
theorem t94898_ok : checkTreeNode 12 85 11 [1,3,10,5,9,0,0,7,0,6,2] [] [] t94898 = true := by
  decide +kernel
def t94897 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t94897_ok : checkTreeNode 12 85 11 [1,3,0,5,9,0,0,7,0,6,2] [10] [] t94897 = true := by
  decide +kernel
def t57909 : CertTree := (.advance 9 11 t94978)
theorem t57909_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,0,9,8,2] [] [] t57909 = true := by
  dsimp only [t57909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94978_ok]
  decide +kernel
def t57908 : CertTree := (.advance 9 11 t94977)
theorem t57908_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,9,0,8,2] [] [] t57908 = true := by
  dsimp only [t57908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94977_ok]
  decide +kernel
def t57907 : CertTree := (.advance 9 11 t94976)
theorem t57907_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,7,0,0,8,2] [] [] t57907 = true := by
  dsimp only [t57907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94976_ok]
  decide +kernel
def t57906 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t57906_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,7,0,0,8,2] [] [] t57906 = true := by
  decide +kernel
def t57905 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t57905_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,0,0,8,2] [9] [] t57905 = true := by
  decide +kernel
def t57904 : CertTree := (.conflictDup 3 5 9 11)
theorem t57904_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,0,8,9,2] [] [] t57904 = true := by
  decide +kernel
def t57903 : CertTree := (.branch false t94972 [(2,t94973),(5,t94974),(9,t94975)])
theorem t57903_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,9,8,0,2] [] [] t57903 = true := by
  dsimp only [t57903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94972_ok,t94973_ok,t94974_ok,t94975_ok]
  decide +kernel
def t57902 : CertTree := (.branch false t94968 [(2,t94969),(7,t94970),(9,t94971)])
theorem t57902_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,7,0,8,0,2] [] [] t57902 = true := by
  dsimp only [t57902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94968_ok,t94969_ok,t94970_ok,t94971_ok]
  decide +kernel
def t57901 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t57901_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,7,0,8,0,2] [] [] t57901 = true := by
  decide +kernel
def t57900 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t57900_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,0,8,0,2] [9] [] t57900 = true := by
  decide +kernel
def t57899 : CertTree := (.conflictDup 3 5 9 11)
theorem t57899_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,8,0,9,2] [] [] t57899 = true := by
  decide +kernel
def t57898 : CertTree := (.branch false t94964 [(2,t94965),(5,t94966),(9,t94967)])
theorem t57898_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,8,9,0,2] [] [] t57898 = true := by
  dsimp only [t57898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94964_ok,t94965_ok,t94966_ok,t94967_ok]
  decide +kernel
def t57897 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t57897_ok : checkTreeNode 12 85 10 [1,3,0,6,5,9,7,8,0,0,2] [] [] t57897 = true := by
  decide +kernel
def t57896 : CertTree := (.conflictDup 2 4 6 8)
theorem t57896_ok : checkTreeNode 12 85 10 [1,3,9,6,5,0,7,8,0,0,2] [] [] t57896 = true := by
  decide +kernel
def t57895 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e4c8314398834518828c2),(1,p 0x175cb4a04a4e44731431882c418820c2),(2,p 0xbae5a50447314318824418820c2),(3,p 0x172d291e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t57895_ok : checkTreeNode 12 85 10 [1,3,0,6,5,0,7,8,0,0,2] [9] [] t57895 = true := by
  decide +kernel
def t57894 : CertTree := (.conflictDup 3 5 9 11)
theorem t57894_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,7,0,0,9,2] [] [] t57894 = true := by
  decide +kernel
def t57893 : CertTree := (.branch false t94960 [(2,t94961),(7,t94962),(9,t94963)])
theorem t57893_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,7,0,9,0,2] [] [] t57893 = true := by
  dsimp only [t57893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94960_ok,t94961_ok,t94962_ok,t94963_ok]
  decide +kernel
def t57892 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57892_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,7,9,0,0,2] [] [] t57892 = true := by
  decide +kernel
def t57891 : CertTree := (.conflictDup 2 4 5 7)
theorem t57891_ok : checkTreeNode 12 85 10 [1,3,9,6,5,8,7,0,0,0,2] [] [] t57891 = true := by
  decide +kernel
def t57890 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57890_ok : checkTreeNode 12 85 10 [1,3,0,6,5,8,7,0,0,0,2] [9] [] t57890 = true := by
  decide +kernel
def t57889 : CertTree := (.advance 9 11 t94959)
theorem t57889_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,0,9,8,2] [] [] t57889 = true := by
  dsimp only [t57889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94959_ok]
  decide +kernel
def t57888 : CertTree := (.dual 9998 [(833,p 0x5cb4a0990730839439c834618830c2),(3334,p 0x94a439ce),(833,p 0x4a52)] [])
theorem t57888_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,9,0,8,2] [] [] t57888 = true := by
  decide +kernel
def t57887 : CertTree := (.dual 9998 [(833,p 0x2eb928388418420a34618830c2),(3334,p 0x264210),(833,p 0x4a52)] [])
theorem t57887_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,9,0,0,8,2] [] [] t57887 = true := by
  decide +kernel
def t57886 : CertTree := (.conflictDup 1 3 4 6)
theorem t57886_ok : checkTreeNode 12 85 10 [1,3,9,6,5,7,0,0,0,8,2] [] [] t57886 = true := by
  decide +kernel
def t57885 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t57885_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,0,0,8,2] [9] [] t57885 = true := by
  decide +kernel
def t57884 : CertTree := (.conflictDup 3 5 9 11)
theorem t57884_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,0,8,9,2] [] [] t57884 = true := by
  decide +kernel
def t57883 : CertTree := (.branch false t94955 [(2,t94956),(6,t94957),(9,t94958)])
theorem t57883_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,9,8,0,2] [] [] t57883 = true := by
  dsimp only [t57883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94955_ok,t94956_ok,t94957_ok,t94958_ok]
  decide +kernel
def t57882 : CertTree := (.branch false t94951 [(2,t94952),(7,t94953),(9,t94954)])
theorem t57882_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,9,0,8,0,2] [] [] t57882 = true := by
  dsimp only [t57882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94951_ok,t94952_ok,t94953_ok,t94954_ok]
  decide +kernel
def t57881 : CertTree := (.conflictDup 1 3 4 6)
theorem t57881_ok : checkTreeNode 12 85 10 [1,3,9,6,5,7,0,0,8,0,2] [] [] t57881 = true := by
  decide +kernel
def t57880 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t57880_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,0,8,0,2] [9] [] t57880 = true := by
  decide +kernel
def t57879 : CertTree := (.conflictDup 3 5 9 11)
theorem t57879_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,8,0,9,2] [] [] t57879 = true := by
  decide +kernel
def t57878 : CertTree := (.branch false t94947 [(2,t94948),(6,t94949),(9,t94950)])
theorem t57878_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,8,9,0,2] [] [] t57878 = true := by
  dsimp only [t57878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94947_ok,t94948_ok,t94949_ok,t94950_ok]
  decide +kernel
def t57877 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57877_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,9,8,0,0,2] [] [] t57877 = true := by
  decide +kernel
def t57876 : CertTree := (.conflictDup 1 3 4 6)
theorem t57876_ok : checkTreeNode 12 85 10 [1,3,9,6,5,7,0,8,0,0,2] [] [] t57876 = true := by
  decide +kernel
def t57875 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t57875_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,0,8,0,0,2] [9] [] t57875 = true := by
  decide +kernel
def t57874 : CertTree := (.conflictDup 3 5 9 11)
theorem t57874_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,8,0,0,9,2] [] [] t57874 = true := by
  decide +kernel
def t57873 : CertTree := (.branch false t94943 [(2,t94944),(7,t94945),(9,t94946)])
theorem t57873_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,8,0,9,0,2] [] [] t57873 = true := by
  dsimp only [t57873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94943_ok,t94944_ok,t94945_ok,t94946_ok]
  decide +kernel
def t57872 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t57872_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,8,9,0,0,2] [] [] t57872 = true := by
  decide +kernel
def t57871 : CertTree := (.conflictDup 2 4 5 7)
theorem t57871_ok : checkTreeNode 12 85 10 [1,3,9,6,5,7,8,0,0,0,2] [] [] t57871 = true := by
  decide +kernel
def t57870 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t57870_ok : checkTreeNode 12 85 10 [1,3,0,6,5,7,8,0,0,0,2] [9] [] t57870 = true := by
  decide +kernel
def t57863 : CertTree := (.branch false t94932 [(2,t94933),(4,t94934),(5,t94935),(6,t94936)])
theorem t57863_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,9,7,6,2] [] [] t57863 = true := by
  dsimp only [t57863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94932_ok,t94933_ok,t94934_ok,t94935_ok,t94936_ok]
  decide +kernel
def t57862 : CertTree := (.branch false t94927 [(2,t94928),(4,t94929),(5,t94930),(7,t94931)])
theorem t57862_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,9,0,7,6,2] [] [] t57862 = true := by
  dsimp only [t57862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94927_ok,t94928_ok,t94929_ok,t94930_ok,t94931_ok]
  decide +kernel
def t57861 : CertTree := (.branch false t94922 [(2,t94923),(4,t94924),(6,t94925),(7,t94926)])
theorem t57861_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,0,0,7,6,2] [] [] t57861 = true := by
  dsimp only [t57861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94922_ok,t94923_ok,t94924_ok,t94925_ok,t94926_ok]
  decide +kernel
def t57860 : CertTree := (.branch false t94917 [(2,t94918),(5,t94919),(6,t94920),(7,t94921)])
theorem t57860_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,0,0,7,6,2] [] [] t57860 = true := by
  dsimp only [t57860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94917_ok,t94918_ok,t94919_ok,t94920_ok,t94921_ok]
  decide +kernel
def t57859 : CertTree := (.conflictDup 0 3 8 10)
theorem t57859_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,0,0,7,6,2] [] [] t57859 = true := by
  decide +kernel
def t57858 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t57858_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,0,7,6,2] [9] [] t57858 = true := by
  decide +kernel
def t57857 : CertTree := (.branch false t94912 [(2,t94913),(4,t94914),(5,t94915),(6,t94916)])
theorem t57857_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,7,9,6,2] [] [] t57857 = true := by
  dsimp only [t57857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94912_ok,t94913_ok,t94914_ok,t94915_ok,t94916_ok]
  decide +kernel
def t57856 : CertTree := (.branch false t94907 [(2,t94908),(4,t94909),(5,t94910),(8,t94911)])
theorem t57856_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,9,7,0,6,2] [] [] t57856 = true := by
  dsimp only [t57856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94907_ok,t94908_ok,t94909_ok,t94910_ok,t94911_ok]
  decide +kernel
def t57855 : CertTree := (.branch false t94902 [(2,t94903),(4,t94904),(6,t94905),(8,t94906)])
theorem t57855_ok : checkTreeNode 12 85 10 [1,3,0,5,0,9,0,7,0,6,2] [] [] t57855 = true := by
  dsimp only [t57855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94902_ok,t94903_ok,t94904_ok,t94905_ok,t94906_ok]
  decide +kernel
def t57854 : CertTree := (.branch false t94897 [(2,t94898),(5,t94899),(6,t94900),(8,t94901)])
theorem t57854_ok : checkTreeNode 12 85 10 [1,3,0,5,9,0,0,7,0,6,2] [] [] t57854 = true := by
  dsimp only [t57854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94897_ok,t94898_ok,t94899_ok,t94900_ok,t94901_ok]
  decide +kernel
def t57853 : CertTree := (.dual 5 [(1,p 0x1729282279a2948),(2,p 0x79a294a)] [])
theorem t57853_ok : checkTreeNode 12 85 10 [1,3,9,5,0,0,0,7,0,6,2] [] [] t57853 = true := by
  decide +kernel
def t57852 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t57852_ok : checkTreeNode 12 85 10 [1,3,0,5,0,0,0,7,0,6,2] [9] [] t57852 = true := by
  decide +kernel
def t30831 : CertTree := (.branch false t57905 [(2,t57906),(5,t57907),(7,t57908),(8,t57909)])
theorem t30831_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,7,0,0,8,2] [] [] t30831 = true := by
  dsimp only [t30831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57905_ok,t57906_ok,t57907_ok,t57908_ok,t57909_ok]
  decide +kernel
def t30830 : CertTree := (.branch false t57900 [(2,t57901),(5,t57902),(7,t57903),(9,t57904)])
theorem t30830_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,7,0,8,0,2] [] [] t30830 = true := by
  dsimp only [t30830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57900_ok,t57901_ok,t57902_ok,t57903_ok,t57904_ok]
  decide +kernel
def t30829 : CertTree := (.branch false t57895 [(2,t57896),(5,t57897),(8,t57898),(9,t57899)])
theorem t30829_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,7,8,0,0,2] [] [] t30829 = true := by
  dsimp only [t30829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57895_ok,t57896_ok,t57897_ok,t57898_ok,t57899_ok]
  decide +kernel
def t30828 : CertTree := (.branch false t57890 [(2,t57891),(7,t57892),(8,t57893),(9,t57894)])
theorem t30828_ok : checkTreeNode 12 85 9 [1,3,0,6,5,8,7,0,0,0,2] [] [] t30828 = true := by
  dsimp only [t30828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57890_ok,t57891_ok,t57892_ok,t57893_ok,t57894_ok]
  decide +kernel
def t30827 : CertTree := (.conflictDup 1 3 3 5)
theorem t30827_ok : checkTreeNode 12 85 9 [1,3,8,6,5,0,7,0,0,0,2] [] [] t30827 = true := by
  decide +kernel
def t30826 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t30826_ok : checkTreeNode 12 85 9 [1,3,0,6,5,0,7,0,0,0,2] [8] [] t30826 = true := by
  decide +kernel
def t30825 : CertTree := (.branch false t57885 [(2,t57886),(6,t57887),(7,t57888),(8,t57889)])
theorem t30825_ok : checkTreeNode 12 85 9 [1,3,0,6,5,7,0,0,0,8,2] [] [] t30825 = true := by
  dsimp only [t30825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57885_ok,t57886_ok,t57887_ok,t57888_ok,t57889_ok]
  decide +kernel
def t30824 : CertTree := (.branch false t57880 [(2,t57881),(6,t57882),(7,t57883),(9,t57884)])
theorem t30824_ok : checkTreeNode 12 85 9 [1,3,0,6,5,7,0,0,8,0,2] [] [] t30824 = true := by
  dsimp only [t30824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57880_ok,t57881_ok,t57882_ok,t57883_ok,t57884_ok]
  decide +kernel
def t30823 : CertTree := (.branch false t57875 [(2,t57876),(6,t57877),(8,t57878),(9,t57879)])
theorem t30823_ok : checkTreeNode 12 85 9 [1,3,0,6,5,7,0,8,0,0,2] [] [] t30823 = true := by
  dsimp only [t30823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57875_ok,t57876_ok,t57877_ok,t57878_ok,t57879_ok]
  decide +kernel
def t30822 : CertTree := (.branch false t57870 [(2,t57871),(7,t57872),(8,t57873),(9,t57874)])
theorem t30822_ok : checkTreeNode 12 85 9 [1,3,0,6,5,7,8,0,0,0,2] [] [] t30822 = true := by
  dsimp only [t30822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57870_ok,t57871_ok,t57872_ok,t57873_ok,t57874_ok]
  decide +kernel
def t30821 : CertTree := (.conflictDup 0 3 4 6)
theorem t30821_ok : checkTreeNode 12 85 9 [1,3,8,6,5,7,0,0,0,0,2] [] [] t30821 = true := by
  decide +kernel
def t30820 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t30820_ok : checkTreeNode 12 85 9 [1,3,0,6,5,7,0,0,0,0,2] [8] [] t30820 = true := by
  decide +kernel
def t30801 : CertTree := (.branch false t57858 [(2,t57859),(4,t57860),(5,t57861),(6,t57862),(7,t57863)])
theorem t30801_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,0,7,6,2] [] [] t30801 = true := by
  dsimp only [t30801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57858_ok,t57859_ok,t57860_ok,t57861_ok,t57862_ok,t57863_ok]
  decide +kernel
def t30800 : CertTree := (.branch false t57852 [(2,t57853),(4,t57854),(5,t57855),(6,t57856),(8,t57857)])
theorem t30800_ok : checkTreeNode 12 85 9 [1,3,0,5,0,0,0,7,0,6,2] [] [] t30800 = true := by
  dsimp only [t30800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57852_ok,t57853_ok,t57854_ok,t57855_ok,t57856_ok,t57857_ok]
  decide +kernel
def t15487 : CertTree := (.branch false t30826 [(2,t30827),(5,t30828),(7,t30829),(8,t30830),(9,t30831)])
theorem t15487_ok : checkTreeNode 12 85 8 [1,3,0,6,5,0,7,0,0,0,2] [] [] t15487 = true := by
  dsimp only [t15487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30826_ok,t30827_ok,t30828_ok,t30829_ok,t30830_ok,t30831_ok]
  decide +kernel
def t15486 : CertTree := (.branch false t30820 [(2,t30821),(6,t30822),(7,t30823),(8,t30824),(9,t30825)])
theorem t15486_ok : checkTreeNode 12 85 8 [1,3,0,6,5,7,0,0,0,0,2] [] [] t15486 = true := by
  dsimp only [t15486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30820_ok,t30821_ok,t30822_ok,t30823_ok,t30824_ok,t30825_ok]
  decide +kernel
def t15485 : CertTree := (.conflictDup 0 3 3 5)
theorem t15485_ok : checkTreeNode 12 85 8 [1,3,7,6,5,0,0,0,0,0,2] [] [] t15485 = true := by
  decide +kernel
def t15484 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t15484_ok : checkTreeNode 12 85 8 [1,3,0,6,5,0,0,0,0,0,2] [7] [] t15484 = true := by
  decide +kernel
def t15476 : CertTree := (.advance 9 11 t30801)
theorem t15476_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,0,7,6,2] [] [] t15476 = true := by
  dsimp only [t15476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30801_ok]
  decide +kernel
def t15475 : CertTree := (.advance 9 11 t30800)
theorem t15475_ok : checkTreeNode 12 85 8 [1,3,0,5,0,0,0,7,0,6,2] [] [] t15475 = true := by
  dsimp only [t15475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30800_ok]
  decide +kernel
end Pure12L85
