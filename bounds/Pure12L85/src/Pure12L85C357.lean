import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206011 : CertTree := (.conflictDup 0 3 8 10)
theorem t206011_ok : checkTreeNode 12 85 15 [1,10,8,4,13,0,6,3,14,5,2] [] [] t206011 = true := by
  decide +kernel
def t206010 : CertTree := (.conflictDup 0 4 5 8)
theorem t206010_ok : checkTreeNode 12 85 15 [1,10,8,4,13,14,6,3,0,5,2] [] [] t206010 = true := by
  decide +kernel
def t206009 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t206009_ok : checkTreeNode 12 85 15 [1,10,8,4,13,0,6,3,0,5,2] [14] [] t206009 = true := by
  decide +kernel
def t206008 : CertTree := (.conflictDup 0 3 8 10)
theorem t206008_ok : checkTreeNode 12 85 15 [1,12,6,4,0,9,8,3,14,5,2] [] [] t206008 = true := by
  decide +kernel
def t206007 : CertTree := (.conflictDup 0 4 4 6)
theorem t206007_ok : checkTreeNode 12 85 15 [1,12,6,4,14,9,8,3,0,5,2] [] [] t206007 = true := by
  decide +kernel
def t206006 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t206006_ok : checkTreeNode 12 85 15 [1,12,6,4,0,9,8,3,0,5,2] [14] [] t206006 = true := by
  decide +kernel
def t196323 : CertTree := (.conflictDup 1 3 8 10)
theorem t196323_ok : checkTreeNode 12 85 14 [1,10,8,4,0,0,6,3,13,5,2] [] [] t196323 = true := by
  decide +kernel
def t196322 : CertTree := (.conflictDup 1 4 5 8)
theorem t196322_ok : checkTreeNode 12 85 14 [1,10,8,4,0,13,6,3,0,5,2] [] [] t196322 = true := by
  decide +kernel
def t196321 : CertTree := (.branch false t206009 [(5,t206010),(8,t206011)])
theorem t196321_ok : checkTreeNode 12 85 14 [1,10,8,4,13,0,6,3,0,5,2] [] [] t196321 = true := by
  dsimp only [t196321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206009_ok,t206010_ok,t206011_ok]
  decide +kernel
def t196320 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t196320_ok : checkTreeNode 12 85 14 [1,10,8,4,0,0,6,3,0,5,2] [13] [] t196320 = true := by
  decide +kernel
def t196319 : CertTree := (.conflictDup 1 3 7 10)
theorem t196319_ok : checkTreeNode 12 85 14 [1,9,12,4,0,6,8,3,13,5,2] [] [] t196319 = true := by
  decide +kernel
def t196318 : CertTree := (.conflictDup 3 5 5 8)
theorem t196318_ok : checkTreeNode 12 85 14 [1,9,12,4,13,6,8,3,0,5,2] [] [] t196318 = true := by
  decide +kernel
def t196317 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196317_ok : checkTreeNode 12 85 14 [1,9,12,4,0,6,8,3,0,5,2] [13] [] t196317 = true := by
  decide +kernel
def t196316 : CertTree := (.conflictDup 4 6 7 10)
theorem t196316_ok : checkTreeNode 12 85 14 [1,8,0,4,6,13,12,3,11,5,2] [] [] t196316 = true := by
  decide +kernel
def t196315 : CertTree := (.conflictDup 1 3 7 11)
theorem t196315_ok : checkTreeNode 12 85 14 [1,8,13,4,6,0,12,3,11,5,2] [] [] t196315 = true := by
  decide +kernel
def t196314 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t196314_ok : checkTreeNode 12 85 14 [1,8,0,4,6,0,12,3,11,5,2] [13] [] t196314 = true := by
  decide +kernel
def t196313 : CertTree := (.branch false t206006 [(4,t206007),(8,t206008)])
theorem t196313_ok : checkTreeNode 12 85 14 [1,12,6,4,0,9,8,3,0,5,2] [] [] t196313 = true := by
  dsimp only [t196313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206006_ok,t206007_ok,t206008_ok]
  decide +kernel
def t176124 : CertTree := (.branch false t196320 [(4,t196321),(5,t196322),(8,t196323)])
theorem t176124_ok : checkTreeNode 12 85 13 [1,10,8,4,0,0,6,3,0,5,2] [] [] t176124 = true := by
  dsimp only [t176124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196320_ok,t196321_ok,t196322_ok,t196323_ok]
  decide +kernel
def t176123 : CertTree := (.conflictDup 5 8 8 10)
theorem t176123_ok : checkTreeNode 12 85 13 [1,9,0,4,0,6,8,3,12,5,2] [] [] t176123 = true := by
  decide +kernel
def t176122 : CertTree := (.dual 12 [(1,p 0xb96940b49c5a4c34618830c2)] [])
theorem t176122_ok : checkTreeNode 12 85 13 [1,9,0,4,12,6,8,3,0,5,2] [] [] t176122 = true := by
  decide +kernel
def t176121 : CertTree := (.branch false t196317 [(4,t196318),(8,t196319)])
theorem t176121_ok : checkTreeNode 12 85 13 [1,9,12,4,0,6,8,3,0,5,2] [] [] t176121 = true := by
  dsimp only [t176121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196317_ok,t196318_ok,t196319_ok]
  decide +kernel
def t176120 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176120_ok : checkTreeNode 12 85 13 [1,9,0,4,0,6,8,3,0,5,2] [12] [] t176120 = true := by
  decide +kernel
def t176119 : CertTree := (.conflictDup 5 8 8 11)
theorem t176119_ok : checkTreeNode 12 85 13 [1,8,0,4,11,6,10,3,12,5,2] [] [] t176119 = true := by
  decide +kernel
def t176118 : CertTree := (.conflictDup 2 4 5 7)
theorem t176118_ok : checkTreeNode 12 85 13 [1,8,12,4,11,6,10,3,0,5,2] [] [] t176118 = true := by
  decide +kernel
def t176117 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176117_ok : checkTreeNode 12 85 13 [1,8,0,4,11,6,10,3,0,5,2] [12] [] t176117 = true := by
  decide +kernel
def t176116 : CertTree := (.conflictDup 0 3 8 11)
theorem t176116_ok : checkTreeNode 12 85 13 [1,8,10,4,11,6,0,3,12,5,2] [] [] t176116 = true := by
  decide +kernel
def t176115 : CertTree := (.conflictDup 3 5 6 8)
theorem t176115_ok : checkTreeNode 12 85 13 [1,8,10,4,11,6,12,3,0,5,2] [] [] t176115 = true := by
  decide +kernel
def t176114 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t176114_ok : checkTreeNode 12 85 13 [1,8,10,4,11,6,0,3,0,5,2] [12] [] t176114 = true := by
  decide +kernel
def t176113 : CertTree := (.branch false t196314 [(2,t196315),(5,t196316)])
theorem t176113_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,12,3,11,5,2] [] [] t176113 = true := by
  dsimp only [t176113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196314_ok,t196315_ok,t196316_ok]
  decide +kernel
def t176112 : CertTree := (.conflictDup 4 6 8 11)
theorem t176112_ok : checkTreeNode 12 85 13 [1,8,0,4,6,12,0,3,11,5,2] [] [] t176112 = true := by
  decide +kernel
def t176111 : CertTree := (.conflictDup 2 4 8 10)
theorem t176111_ok : checkTreeNode 12 85 13 [1,8,12,4,6,0,0,3,11,5,2] [] [] t176111 = true := by
  decide +kernel
def t176110 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t176110_ok : checkTreeNode 12 85 13 [1,8,0,4,6,0,0,3,11,5,2] [12] [] t176110 = true := by
  decide +kernel
def t176109 : CertTree := (.conflictDup 4 6 8 10)
theorem t176109_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,0,3,12,5,2] [] [] t176109 = true := by
  decide +kernel
def t176108 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t176108_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,12,3,0,5,2] [] [] t176108 = true := by
  decide +kernel
def t176107 : CertTree := (.conflictDup 0 3 3 6)
theorem t176107_ok : checkTreeNode 12 85 13 [1,8,12,4,6,11,0,3,0,5,2] [] [] t176107 = true := by
  decide +kernel
def t176106 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176106_ok : checkTreeNode 12 85 13 [1,8,0,4,6,11,0,3,0,5,2] [12] [] t176106 = true := by
  decide +kernel
def t176105 : CertTree := (.conflictDup 5 7 8 10)
theorem t176105_ok : checkTreeNode 12 85 13 [1,0,6,4,0,9,8,3,12,5,2] [] [] t176105 = true := by
  decide +kernel
def t176104 : CertTree := (.dual 9998 [(707,p 0x5cb4a05a4e2526162882),(115,p 0x5cb4a05a4e2526122082),(181,p 0x2e5a502d27122082),(148,p 0x25290e1882),(148,p 0xe1882),(691,p 0xa1082)] [])
theorem t176104_ok : checkTreeNode 12 85 13 [1,0,6,4,12,9,8,3,0,5,2] [] [] t176104 = true := by
  decide +kernel
def t176103 : CertTree := (.advance 0 2 t196313)
theorem t176103_ok : checkTreeNode 12 85 13 [1,12,6,4,0,9,8,3,0,5,2] [] [] t176103 = true := by
  dsimp only [t176103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196313_ok]
  decide +kernel
def t176102 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t176102_ok : checkTreeNode 12 85 13 [1,0,6,4,0,9,8,3,0,5,2] [12] [] t176102 = true := by
  decide +kernel
def t142646 : CertTree := (.advance 2 4 t176124)
theorem t142646_ok : checkTreeNode 12 85 12 [1,10,8,4,0,0,6,3,0,5,2] [] [] t142646 = true := by
  dsimp only [t142646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176124_ok]
  decide +kernel
def t142645 : CertTree := (.branch false t176120 [(2,t176121),(4,t176122),(8,t176123)])
theorem t142645_ok : checkTreeNode 12 85 12 [1,9,0,4,0,6,8,3,0,5,2] [] [] t142645 = true := by
  dsimp only [t142645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176120_ok,t176121_ok,t176122_ok,t176123_ok]
  decide +kernel
def t142644 : CertTree := (.conflictDup 3 6 8 11)
theorem t142644_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,0,3,11,5,2] [] [] t142644 = true := by
  decide +kernel
def t142643 : CertTree := (.conflictDup 4 6 6 8)
theorem t142643_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,11,3,0,5,2] [] [] t142643 = true := by
  decide +kernel
def t142642 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142642_ok : checkTreeNode 12 85 12 [1,9,11,4,8,6,0,3,0,5,2] [] [] t142642 = true := by
  decide +kernel
def t142641 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142641_ok : checkTreeNode 12 85 12 [1,9,0,4,8,6,0,3,0,5,2] [11] [] t142641 = true := by
  decide +kernel
def t142640 : CertTree := (.conflictDup 0 3 8 11)
theorem t142640_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,0,3,11,5,2] [] [] t142640 = true := by
  decide +kernel
def t142639 : CertTree := (.conflictDup 1 3 5 7)
theorem t142639_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,11,3,0,5,2] [] [] t142639 = true := by
  decide +kernel
def t142638 : CertTree := (.conflictDup 1 3 4 6)
theorem t142638_ok : checkTreeNode 12 85 12 [1,9,8,4,11,6,0,3,0,5,2] [] [] t142638 = true := by
  decide +kernel
def t142637 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142637_ok : checkTreeNode 12 85 12 [1,9,8,4,0,6,0,3,0,5,2] [11] [] t142637 = true := by
  decide +kernel
def t142636 : CertTree := (.conflictDup 5 7 8 10)
theorem t142636_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,10,3,11,5,2] [] [] t142636 = true := by
  decide +kernel
def t142635 : CertTree := (.branch false t176117 [(2,t176118),(8,t176119)])
theorem t142635_ok : checkTreeNode 12 85 12 [1,8,0,4,11,6,10,3,0,5,2] [] [] t142635 = true := by
  dsimp only [t142635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176117_ok,t176118_ok,t176119_ok]
  decide +kernel
def t142634 : CertTree := (.conflictDup 1 3 5 8)
theorem t142634_ok : checkTreeNode 12 85 12 [1,8,11,4,0,6,10,3,0,5,2] [] [] t142634 = true := by
  decide +kernel
def t142633 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142633_ok : checkTreeNode 12 85 12 [1,8,0,4,0,6,10,3,0,5,2] [11] [] t142633 = true := by
  decide +kernel
def t142632 : CertTree := (.conflictDup 4 6 8 10)
theorem t142632_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,0,3,11,5,2] [] [] t142632 = true := by
  decide +kernel
def t142631 : CertTree := (.conflictDup 3 5 6 8)
theorem t142631_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,11,3,0,5,2] [] [] t142631 = true := by
  decide +kernel
def t142630 : CertTree := (.conflictDup 0 3 3 6)
theorem t142630_ok : checkTreeNode 12 85 12 [1,8,11,4,10,6,0,3,0,5,2] [] [] t142630 = true := by
  decide +kernel
def t142629 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142629_ok : checkTreeNode 12 85 12 [1,8,0,4,10,6,0,3,0,5,2] [11] [] t142629 = true := by
  decide +kernel
def t142628 : CertTree := (.conflictDup 1 3 8 11)
theorem t142628_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,0,3,11,5,2] [] [] t142628 = true := by
  decide +kernel
def t142627 : CertTree := (.conflictDup 2 4 6 8)
theorem t142627_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,11,3,0,5,2] [] [] t142627 = true := by
  decide +kernel
def t142626 : CertTree := (.branch false t176114 [(6,t176115),(8,t176116)])
theorem t142626_ok : checkTreeNode 12 85 12 [1,8,10,4,11,6,0,3,0,5,2] [] [] t142626 = true := by
  dsimp only [t142626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176114_ok,t176115_ok,t176116_ok]
  decide +kernel
def t142625 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142625_ok : checkTreeNode 12 85 12 [1,8,10,4,0,6,0,3,0,5,2] [11] [] t142625 = true := by
  decide +kernel
def t142624 : CertTree := (.branch false t176110 [(2,t176111),(5,t176112),(6,t176113)])
theorem t142624_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,0,3,11,5,2] [] [] t142624 = true := by
  dsimp only [t142624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176110_ok,t176111_ok,t176112_ok,t176113_ok]
  decide +kernel
def t142623 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t142623_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,11,3,0,5,2] [] [] t142623 = true := by
  decide +kernel
def t142622 : CertTree := (.branch false t176106 [(2,t176107),(6,t176108),(8,t176109)])
theorem t142622_ok : checkTreeNode 12 85 12 [1,8,0,4,6,11,0,3,0,5,2] [] [] t142622 = true := by
  dsimp only [t142622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176106_ok,t176107_ok,t176108_ok,t176109_ok]
  decide +kernel
def t142621 : CertTree := (.dual 10003 [(455,p 0xb9694154483143188),(909,p 0xb9694134483143188),(454,p 0x318c)] [])
theorem t142621_ok : checkTreeNode 12 85 12 [1,8,11,4,6,0,0,3,0,5,2] [] [] t142621 = true := by
  decide +kernel
def t142620 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t142620_ok : checkTreeNode 12 85 12 [1,8,0,4,6,0,0,3,0,5,2] [11] [] t142620 = true := by
  decide +kernel
def t142619 : CertTree := (.branch false t176102 [(1,t176103),(4,t176104),(8,t176105)])
theorem t142619_ok : checkTreeNode 12 85 12 [1,0,6,4,0,9,8,3,0,5,2] [] [] t142619 = true := by
  dsimp only [t142619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176102_ok,t176103_ok,t176104_ok,t176105_ok]
  decide +kernel
def t142618 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142618_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,9,3,11,5,2] [] [] t142618 = true := by
  decide +kernel
def t142617 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t142617_ok : checkTreeNode 12 85 12 [1,0,6,4,11,8,9,3,0,5,2] [] [] t142617 = true := by
  decide +kernel
def t142616 : CertTree := (.conflictDup 0 2 6 8)
theorem t142616_ok : checkTreeNode 12 85 12 [1,11,6,4,0,8,9,3,0,5,2] [] [] t142616 = true := by
  decide +kernel
def t142615 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t142615_ok : checkTreeNode 12 85 12 [1,0,6,4,0,8,9,3,0,5,2] [11] [] t142615 = true := by
  decide +kernel
def t103543 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103543_ok : checkTreeNode 12 85 11 [1,0,8,4,0,0,6,3,10,5,2] [] [] t103543 = true := by
  decide +kernel
def t103542 : CertTree := (.dual 9998 [(833,p 0x5cb4a05a4e2d2622414818a3162882),(1667,p 0xa1082)] [])
theorem t103542_ok : checkTreeNode 12 85 11 [1,0,8,4,0,10,6,3,0,5,2] [] [] t103542 = true := by
  decide +kernel
def t103541 : CertTree := (.dual 10003 [(526,p 0x5cb4a05a4e4c8314418818c3162882),(527,p 0x2e5a502d2722418a1cc4162082)] [])
theorem t103541_ok : checkTreeNode 12 85 11 [1,0,8,4,10,0,6,3,0,5,2] [] [] t103541 = true := by
  decide +kernel
def t103540 : CertTree := (.advance 0 2 t142646)
theorem t103540_ok : checkTreeNode 12 85 11 [1,10,8,4,0,0,6,3,0,5,2] [] [] t103540 = true := by
  dsimp only [t103540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142646_ok]
  decide +kernel
def t103539 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t103539_ok : checkTreeNode 12 85 11 [1,0,8,4,0,0,6,3,0,5,2] [10] [] t103539 = true := by
  decide +kernel
def t103538 : CertTree := (.conflictDup 5 8 8 11)
theorem t103538_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,3,10,5,2] [] [] t103538 = true := by
  decide +kernel
def t103537 : CertTree := (.conflictDup 3 5 5 7)
theorem t103537_ok : checkTreeNode 12 85 11 [1,0,9,4,10,6,8,3,0,5,2] [] [] t103537 = true := by
  decide +kernel
def t103536 : CertTree := (.conflictDup 0 2 6 8)
theorem t103536_ok : checkTreeNode 12 85 11 [1,10,9,4,0,6,8,3,0,5,2] [] [] t103536 = true := by
  decide +kernel
def t103535 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t103535_ok : checkTreeNode 12 85 11 [1,0,9,4,0,6,8,3,0,5,2] [10] [] t103535 = true := by
  decide +kernel
def t103534 : CertTree := (.advance 6 8 t142645)
theorem t103534_ok : checkTreeNode 12 85 11 [1,9,0,4,0,6,8,3,0,5,2] [] [] t103534 = true := by
  dsimp only [t103534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142645_ok]
  decide +kernel
def t103533 : CertTree := (.branch false t142641 [(2,t142642),(6,t142643),(8,t142644)])
theorem t103533_ok : checkTreeNode 12 85 11 [1,9,0,4,8,6,0,3,0,5,2] [] [] t103533 = true := by
  dsimp only [t103533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142641_ok,t142642_ok,t142643_ok,t142644_ok]
  decide +kernel
def t103532 : CertTree := (.branch false t142637 [(4,t142638),(6,t142639),(8,t142640)])
theorem t103532_ok : checkTreeNode 12 85 11 [1,9,8,4,0,6,0,3,0,5,2] [] [] t103532 = true := by
  dsimp only [t103532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142637_ok,t142638_ok,t142639_ok,t142640_ok]
  decide +kernel
def t103531 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t103531_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,3,10,5,2] [] [] t103531 = true := by
  decide +kernel
def t103530 : CertTree := (.branch false t142633 [(2,t142634),(4,t142635),(8,t142636)])
theorem t103530_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,10,3,0,5,2] [] [] t103530 = true := by
  dsimp only [t103530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142633_ok,t142634_ok,t142635_ok,t142636_ok]
  decide +kernel
def t103529 : CertTree := (.branch false t142629 [(2,t142630),(6,t142631),(8,t142632)])
theorem t103529_ok : checkTreeNode 12 85 11 [1,8,0,4,10,6,0,3,0,5,2] [] [] t103529 = true := by
  dsimp only [t103529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142629_ok,t142630_ok,t142631_ok,t142632_ok]
  decide +kernel
def t103528 : CertTree := (.branch false t142625 [(4,t142626),(6,t142627),(8,t142628)])
theorem t103528_ok : checkTreeNode 12 85 11 [1,8,10,4,0,6,0,3,0,5,2] [] [] t103528 = true := by
  dsimp only [t103528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142625_ok,t142626_ok,t142627_ok,t142628_ok]
  decide +kernel
def t103527 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103527_ok : checkTreeNode 12 85 11 [1,8,0,4,0,6,0,3,0,5,2] [10] [] t103527 = true := by
  decide +kernel
def t103526 : CertTree := (.branch false t142620 [(2,t142621),(5,t142622),(6,t142623),(8,t142624)])
theorem t103526_ok : checkTreeNode 12 85 11 [1,8,0,4,6,0,0,3,0,5,2] [] [] t103526 = true := by
  dsimp only [t103526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142620_ok,t142621_ok,t142622_ok,t142623_ok,t142624_ok]
  decide +kernel
def t103525 : CertTree := (.advance 6 8 t142619)
theorem t103525_ok : checkTreeNode 12 85 11 [1,0,6,4,0,9,8,3,0,5,2] [] [] t103525 = true := by
  dsimp only [t103525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142619_ok]
  decide +kernel
def t103524 : CertTree := (.branch false t142615 [(1,t142616),(4,t142617),(8,t142618)])
theorem t103524_ok : checkTreeNode 12 85 11 [1,0,6,4,0,8,9,3,0,5,2] [] [] t103524 = true := by
  dsimp only [t103524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142615_ok,t142616_ok,t142617_ok,t142618_ok]
  decide +kernel
def t65577 : CertTree := (.branch false t103539 [(1,t103540),(4,t103541),(5,t103542),(8,t103543)])
theorem t65577_ok : checkTreeNode 12 85 10 [1,0,8,4,0,0,6,3,0,5,2] [] [] t65577 = true := by
  dsimp only [t65577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103539_ok,t103540_ok,t103541_ok,t103542_ok,t103543_ok]
  decide +kernel
def t65576 : CertTree := (.conflictDup 5 7 8 10)
theorem t65576_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,3,9,5,2] [] [] t65576 = true := by
  decide +kernel
def t65575 : CertTree := (.dual 9996 [(208,p 0x172d2816938b49879a3082),(625,p 0x172d2816938b4987922082),(1667,p 0x38a1082)] [])
theorem t65575_ok : checkTreeNode 12 85 10 [1,0,0,4,9,6,8,3,0,5,2] [] [] t65575 = true := by
  decide +kernel
def t65574 : CertTree := (.branch false t103535 [(1,t103536),(4,t103537),(8,t103538)])
theorem t65574_ok : checkTreeNode 12 85 10 [1,0,9,4,0,6,8,3,0,5,2] [] [] t65574 = true := by
  dsimp only [t65574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103535_ok,t103536_ok,t103537_ok,t103538_ok]
  decide +kernel
def t65573 : CertTree := (.advance 0 2 t103534)
theorem t65573_ok : checkTreeNode 12 85 10 [1,9,0,4,0,6,8,3,0,5,2] [] [] t65573 = true := by
  dsimp only [t65573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103534_ok]
  decide +kernel
def t65572 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t65572_ok : checkTreeNode 12 85 10 [1,0,0,4,0,6,8,3,0,5,2] [9] [] t65572 = true := by
  decide +kernel
def t65571 : CertTree := (.conflictDup 4 6 8 10)
theorem t65571_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,0,3,9,5,2] [] [] t65571 = true := by
  decide +kernel
def t65570 : CertTree := (.conflictDup 3 5 6 8)
theorem t65570_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,9,3,0,5,2] [] [] t65570 = true := by
  decide +kernel
def t65569 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65569_ok : checkTreeNode 12 85 10 [1,0,9,4,8,6,0,3,0,5,2] [] [] t65569 = true := by
  decide +kernel
def t65568 : CertTree := (.advance 0 2 t103533)
theorem t65568_ok : checkTreeNode 12 85 10 [1,9,0,4,8,6,0,3,0,5,2] [] [] t65568 = true := by
  dsimp only [t65568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103533_ok]
  decide +kernel
def t65567 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65567_ok : checkTreeNode 12 85 10 [1,0,0,4,8,6,0,3,0,5,2] [9] [] t65567 = true := by
  decide +kernel
def t65566 : CertTree := (.conflictDup 2 4 7 9)
theorem t65566_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,0,3,9,5,2] [] [] t65566 = true := by
  decide +kernel
def t65565 : CertTree := (.conflictDup 2 4 6 8)
theorem t65565_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,9,3,0,5,2] [] [] t65565 = true := by
  decide +kernel
def t65564 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65564_ok : checkTreeNode 12 85 10 [1,0,8,4,9,6,0,3,0,5,2] [] [] t65564 = true := by
  decide +kernel
def t65563 : CertTree := (.advance 0 2 t103532)
theorem t65563_ok : checkTreeNode 12 85 10 [1,9,8,4,0,6,0,3,0,5,2] [] [] t65563 = true := by
  dsimp only [t65563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103532_ok]
  decide +kernel
def t65562 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65562_ok : checkTreeNode 12 85 10 [1,0,8,4,0,6,0,3,0,5,2] [9] [] t65562 = true := by
  decide +kernel
def t65561 : CertTree := (.branch false t103527 [(2,t103528),(4,t103529),(6,t103530),(8,t103531)])
theorem t65561_ok : checkTreeNode 12 85 10 [1,8,0,4,0,6,0,3,0,5,2] [] [] t65561 = true := by
  dsimp only [t65561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103527_ok,t103528_ok,t103529_ok,t103530_ok,t103531_ok]
  decide +kernel
def t65560 : CertTree := (.conflictDup 4 6 8 10)
theorem t65560_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,0,3,9,5,2] [] [] t65560 = true := by
  decide +kernel
def t65559 : CertTree := (.dual 9996 [(208,p 0x172d2816938b49879a3082),(625,p 0x172d2816938b4987922082),(1667,p 0x38a1082)] [])
theorem t65559_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,9,3,0,5,2] [] [] t65559 = true := by
  decide +kernel
def t65558 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65558_ok : checkTreeNode 12 85 10 [1,0,9,4,6,8,0,3,0,5,2] [] [] t65558 = true := by
  decide +kernel
def t65557 : CertTree := (.conflictDup 0 2 3 5)
theorem t65557_ok : checkTreeNode 12 85 10 [1,9,0,4,6,8,0,3,0,5,2] [] [] t65557 = true := by
  decide +kernel
def t65556 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t65556_ok : checkTreeNode 12 85 10 [1,0,0,4,6,8,0,3,0,5,2] [9] [] t65556 = true := by
  decide +kernel
def t65555 : CertTree := (.advance 3 5 t103526)
theorem t65555_ok : checkTreeNode 12 85 10 [1,8,0,4,6,0,0,3,0,5,2] [] [] t65555 = true := by
  dsimp only [t65555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103526_ok]
  decide +kernel
def t65554 : CertTree := (.dual 48 [(2,p 0x9a2394818a3162882),(1,p 0x89e314814a3122082),(2,p 0x44f18a4122082),(3,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65554_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,8,3,9,5,2] [] [] t65554 = true := by
  decide +kernel
def t65553 : CertTree := (.advance 2 4 t103525)
theorem t65553_ok : checkTreeNode 12 85 10 [1,0,6,4,0,9,8,3,0,5,2] [] [] t65553 = true := by
  dsimp only [t65553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103525_ok]
  decide +kernel
def t65552 : CertTree := (.dual 10000 [(370,p 0x5cb4a05a4e44831441881cc3162882),(741,p 0x2e5a502d2722418a1cc4162882),(556,p 0xa1082)] [])
theorem t65552_ok : checkTreeNode 12 85 10 [1,0,6,4,9,0,8,3,0,5,2] [] [] t65552 = true := by
  decide +kernel
def t65551 : CertTree := (.conflictDup 0 2 2 4)
theorem t65551_ok : checkTreeNode 12 85 10 [1,9,6,4,0,0,8,3,0,5,2] [] [] t65551 = true := by
  decide +kernel
def t65550 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394818a3162882),(1,p 0xb96940949c89e314814a3122082),(2,p 0x2e5a5044f18a4122082),(3,p 0x5a523cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t65550_ok : checkTreeNode 12 85 10 [1,0,6,4,0,0,8,3,0,5,2] [9] [] t65550 = true := by
  decide +kernel
def t65549 : CertTree := (.dual 10002 [(556,p 0x1320e61e314818a3122082),(277,p 0x1320e61e314814a3122082),(556,p 0x1120e61e314814a3122082),(278,p 0x111ce61a294814a3122082)] [])
theorem t65549_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,0,3,9,5,2] [] [] t65549 = true := by
  decide +kernel
def t65548 : CertTree := (.advance 2 4 t103524)
theorem t65548_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,9,3,0,5,2] [] [] t65548 = true := by
  dsimp only [t65548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103524_ok]
  decide +kernel
def t65547 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t65547_ok : checkTreeNode 12 85 10 [1,0,6,4,9,8,0,3,0,5,2] [] [] t65547 = true := by
  decide +kernel
def t65546 : CertTree := (.conflictDup 0 2 2 4)
theorem t65546_ok : checkTreeNode 12 85 10 [1,9,6,4,0,8,0,3,0,5,2] [] [] t65546 = true := by
  decide +kernel
def t65545 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t65545_ok : checkTreeNode 12 85 10 [1,0,6,4,0,8,0,3,0,5,2] [9] [] t65545 = true := by
  decide +kernel
def t35192 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t35192_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,3,8,5,2] [] [] t35192 = true := by
  decide +kernel
def t35191 : CertTree := (.dual 10000 [(417,p 0xb96940b49c5a4c4482907962882),(416,p 0xb96940b49c5a4c4482906922082),(417,p 0x529438a1082),(1667,p 0x38a1082)] [])
theorem t35191_ok : checkTreeNode 12 85 9 [1,0,0,4,0,8,6,3,0,5,2] [] [] t35191 = true := by
  decide +kernel
def t35190 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t35190_ok : checkTreeNode 12 85 9 [1,0,0,4,8,0,6,3,0,5,2] [] [] t35190 = true := by
  decide +kernel
def t35189 : CertTree := (.advance 6 8 t65577)
theorem t35189_ok : checkTreeNode 12 85 9 [1,0,8,4,0,0,6,3,0,5,2] [] [] t35189 = true := by
  dsimp only [t35189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65577_ok]
  decide +kernel
def t35188 : CertTree := (.conflictDup 0 2 6 8)
theorem t35188_ok : checkTreeNode 12 85 9 [1,8,0,4,0,0,6,3,0,5,2] [] [] t35188 = true := by
  decide +kernel
def t35187 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t35187_ok : checkTreeNode 12 85 9 [1,0,0,4,0,0,6,3,0,5,2] [8] [] t35187 = true := by
  decide +kernel
def t35186 : CertTree := (.dual 8 [(1,p 0x2641cc3462904922082),(1,p 0x2239cc34629048a1082)] [])
theorem t35186_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,3,8,5,2] [] [] t35186 = true := by
  decide +kernel
def t35185 : CertTree := (.branch false t65572 [(1,t65573),(2,t65574),(4,t65575),(8,t65576)])
theorem t35185_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,8,3,0,5,2] [] [] t35185 = true := by
  dsimp only [t35185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65572_ok,t65573_ok,t65574_ok,t65575_ok,t65576_ok]
  decide +kernel
def t35184 : CertTree := (.branch false t65567 [(1,t65568),(2,t65569),(6,t65570),(8,t65571)])
theorem t35184_ok : checkTreeNode 12 85 9 [1,0,0,4,8,6,0,3,0,5,2] [] [] t35184 = true := by
  dsimp only [t35184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65567_ok,t65568_ok,t65569_ok,t65570_ok,t65571_ok]
  decide +kernel
def t35183 : CertTree := (.branch false t65562 [(1,t65563),(4,t65564),(6,t65565),(8,t65566)])
theorem t35183_ok : checkTreeNode 12 85 9 [1,0,8,4,0,6,0,3,0,5,2] [] [] t35183 = true := by
  dsimp only [t35183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65562_ok,t65563_ok,t65564_ok,t65565_ok,t65566_ok]
  decide +kernel
def t35182 : CertTree := (.advance 0 2 t65561)
theorem t35182_ok : checkTreeNode 12 85 9 [1,8,0,4,0,6,0,3,0,5,2] [] [] t35182 = true := by
  dsimp only [t35182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65561_ok]
  decide +kernel
def t35181 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35181_ok : checkTreeNode 12 85 9 [1,0,0,4,0,6,0,3,0,5,2] [8] [] t35181 = true := by
  decide +kernel
def t35180 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t35180_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,0,3,8,5,2] [] [] t35180 = true := by
  decide +kernel
def t35179 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t35179_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,8,3,0,5,2] [] [] t35179 = true := by
  decide +kernel
def t35178 : CertTree := (.branch false t65556 [(1,t65557),(2,t65558),(6,t65559),(8,t65560)])
theorem t35178_ok : checkTreeNode 12 85 9 [1,0,0,4,6,8,0,3,0,5,2] [] [] t35178 = true := by
  dsimp only [t35178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65556_ok,t65557_ok,t65558_ok,t65559_ok,t65560_ok]
  decide +kernel
def t35177 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35177_ok : checkTreeNode 12 85 9 [1,0,8,4,6,0,0,3,0,5,2] [] [] t35177 = true := by
  decide +kernel
def t35176 : CertTree := (.advance 0 2 t65555)
theorem t35176_ok : checkTreeNode 12 85 9 [1,8,0,4,6,0,0,3,0,5,2] [] [] t35176 = true := by
  dsimp only [t35176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65555_ok]
  decide +kernel
def t35175 : CertTree := (.dual 48 [(2,p 0x172d282e99062873106962882),(1,p 0x172d282688e62863105922082),(2,p 0x172d282288e62863104922082),(3,p 0x1694913c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t35175_ok : checkTreeNode 12 85 9 [1,0,0,4,6,0,0,3,0,5,2] [8] [] t35175 = true := by
  decide +kernel
def t35174 : CertTree := (.dual 48 [(2,p 0x2e9a2394818a3162882),(1,p 0x2689e314814a3122082),(2,p 0x1144f18a4122082),(3,p 0x113cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35174_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,0,3,8,5,2] [] [] t35174 = true := by
  decide +kernel
def t35173 : CertTree := (.branch false t65550 [(1,t65551),(4,t65552),(5,t65553),(8,t65554)])
theorem t35173_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,8,3,0,5,2] [] [] t35173 = true := by
  dsimp only [t35173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65550_ok,t65551_ok,t65552_ok,t65553_ok,t65554_ok]
  decide +kernel
def t35172 : CertTree := (.branch false t65545 [(1,t65546),(4,t65547),(6,t65548),(8,t65549)])
theorem t35172_ok : checkTreeNode 12 85 9 [1,0,6,4,0,8,0,3,0,5,2] [] [] t35172 = true := by
  dsimp only [t35172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65545_ok,t65546_ok,t65547_ok,t65548_ok,t65549_ok]
  decide +kernel
def t35171 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t35171_ok : checkTreeNode 12 85 9 [1,0,6,4,8,0,0,3,0,5,2] [] [] t35171 = true := by
  decide +kernel
def t35170 : CertTree := (.dual 10002 [(1667,p 0x2e5a504513452902946),(3333,p 0x79a294a)] [])
theorem t35170_ok : checkTreeNode 12 85 9 [1,8,6,4,0,0,0,3,0,5,2] [] [] t35170 = true := by
  decide +kernel
def t35169 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394818a3162882),(1,p 0x172d282689e314814a3122082),(2,p 0xb96941144f18a4122082),(3,p 0x1694913cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35169_ok : checkTreeNode 12 85 9 [1,0,6,4,0,0,0,3,0,5,2] [8] [] t35169 = true := by
  decide +kernel
def t17803 : CertTree := (.branch false t35187 [(1,t35188),(2,t35189),(4,t35190),(5,t35191),(8,t35192)])
theorem t17803_ok : checkTreeNode 12 85 8 [1,0,0,4,0,0,6,3,0,5,2] [] [] t17803 = true := by
  dsimp only [t17803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35187_ok,t35188_ok,t35189_ok,t35190_ok,t35191_ok,t35192_ok]
  decide +kernel
def t17802 : CertTree := (.branch false t35181 [(1,t35182),(2,t35183),(4,t35184),(6,t35185),(8,t35186)])
theorem t17802_ok : checkTreeNode 12 85 8 [1,0,0,4,0,6,0,3,0,5,2] [] [] t17802 = true := by
  dsimp only [t17802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35181_ok,t35182_ok,t35183_ok,t35184_ok,t35185_ok,t35186_ok]
  decide +kernel
def t17801 : CertTree := (.branch false t35175 [(1,t35176),(2,t35177),(5,t35178),(6,t35179),(8,t35180)])
theorem t17801_ok : checkTreeNode 12 85 8 [1,0,0,4,6,0,0,3,0,5,2] [] [] t17801 = true := by
  dsimp only [t17801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35175_ok,t35176_ok,t35177_ok,t35178_ok,t35179_ok,t35180_ok]
  decide +kernel
def t17800 : CertTree := (.branch false t35169 [(1,t35170),(4,t35171),(5,t35172),(6,t35173),(8,t35174)])
theorem t17800_ok : checkTreeNode 12 85 8 [1,0,6,4,0,0,0,3,0,5,2] [] [] t17800 = true := by
  dsimp only [t17800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35169_ok,t35170_ok,t35171_ok,t35172_ok,t35173_ok,t35174_ok]
  decide +kernel
def t8316 : CertTree := (.dual 10004 [(152,p 0x5d34472906922082),(1212,p 0x4d13c62905922082),(151,p 0x44d34629048a1082),(758,p 0x3cd14a50a1082)] [])
theorem t8316_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,3,6,5,2] [] [] t8316 = true := by
  decide +kernel
def t8315 : CertTree := (.advance 9 11 t17803)
theorem t8315_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,6,3,0,5,2] [] [] t8315 = true := by
  dsimp only [t8315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17803_ok]
  decide +kernel
def t8314 : CertTree := (.advance 9 11 t17802)
theorem t8314_ok : checkTreeNode 12 85 7 [1,0,0,4,0,6,0,3,0,5,2] [] [] t8314 = true := by
  dsimp only [t8314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17802_ok]
  decide +kernel
def t8313 : CertTree := (.advance 9 11 t17801)
theorem t8313_ok : checkTreeNode 12 85 7 [1,0,0,4,6,0,0,3,0,5,2] [] [] t8313 = true := by
  dsimp only [t8313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17801_ok]
  decide +kernel
def t8312 : CertTree := (.advance 9 11 t17800)
theorem t8312_ok : checkTreeNode 12 85 7 [1,0,6,4,0,0,0,3,0,5,2] [] [] t8312 = true := by
  dsimp only [t8312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17800_ok]
  decide +kernel
def t8311 : CertTree := (.conflictDup 0 2 9 11)
theorem t8311_ok : checkTreeNode 12 85 7 [1,6,0,4,0,0,0,3,0,5,2] [] [] t8311 = true := by
  decide +kernel
def t8310 : CertTree := (.dual 48 [(2,p 0x2e5a505d34472906962882),(1,p 0x2e5a504d13c62905922082),(2,p 0x2e5a504513c62904922082),(3,p 0x5a5244f34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t8310_ok : checkTreeNode 12 85 7 [1,0,0,4,0,0,0,3,0,5,2] [6] [] t8310 = true := by
  decide +kernel
def t3141 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t3141_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,0,3,0,0,2] [5] [] t3141 = true := by
  decide +kernel
def t3140 : CertTree := (.branch false t8310 [(1,t8311),(2,t8312),(4,t8313),(5,t8314),(6,t8315),(8,t8316)])
theorem t3140_ok : checkTreeNode 12 85 6 [1,0,0,4,0,0,0,3,0,5,2] [] [] t3140 = true := by
  dsimp only [t3140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8310_ok,t8311_ok,t8312_ok,t8313_ok,t8314_ok,t8315_ok,t8316_ok]
  decide +kernel
end Pure12L85
