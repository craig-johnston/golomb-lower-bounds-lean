import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209946 : CertTree := (.conflictDup 0 4 7 10)
theorem t209946_ok : checkTreeNode 12 85 16 [2,1,15,5,9,12,8,10,6,7,4] [] [] t209946 = true := by
  decide +kernel
def t209945 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t209945_ok : checkTreeNode 12 85 16 [2,1,0,5,9,12,8,10,6,7,4] [15] [] t209945 = true := by
  decide +kernel
def t207071 : CertTree := (.branch false t209945 [(2,t209946)])
theorem t207071_ok : checkTreeNode 12 85 15 [2,1,0,5,9,12,8,10,6,7,4] [] [] t207071 = true := by
  dsimp only [t207071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209945_ok,t209946_ok]
  decide +kernel
def t198712 : CertTree := (.advance 3 5 t207071)
theorem t198712_ok : checkTreeNode 12 85 14 [2,1,0,5,9,12,8,10,6,7,4] [] [] t198712 = true := by
  dsimp only [t198712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207071_ok]
  decide +kernel
def t180132 : CertTree := (.conflictDup 5 7 7 10)
theorem t180132_ok : checkTreeNode 12 85 13 [2,1,0,5,10,9,12,8,6,7,4] [] [] t180132 = true := by
  decide +kernel
def t180131 : CertTree := (.conflictDup 2 4 8 11)
theorem t180131_ok : checkTreeNode 12 85 13 [2,1,12,5,10,9,0,8,6,7,4] [] [] t180131 = true := by
  decide +kernel
def t180130 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t180130_ok : checkTreeNode 12 85 13 [2,1,0,5,10,9,0,8,6,7,4] [12] [] t180130 = true := by
  decide +kernel
def t180129 : CertTree := (.advance 8 10 t198712)
theorem t180129_ok : checkTreeNode 12 85 13 [2,1,0,5,9,12,8,10,6,7,4] [] [] t180129 = true := by
  dsimp only [t180129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198712_ok]
  decide +kernel
def t180128 : CertTree := (.conflictDup 2 4 8 11)
theorem t180128_ok : checkTreeNode 12 85 13 [2,1,12,5,9,0,8,10,6,7,4] [] [] t180128 = true := by
  decide +kernel
def t180127 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180127_ok : checkTreeNode 12 85 13 [2,1,0,5,9,0,8,10,6,7,4] [12] [] t180127 = true := by
  decide +kernel
def t180126 : CertTree := (.conflictDup 5 7 7 9)
theorem t180126_ok : checkTreeNode 12 85 13 [2,1,0,5,9,10,8,12,6,7,4] [] [] t180126 = true := by
  decide +kernel
def t180125 : CertTree := (.conflictDup 2 4 8 11)
theorem t180125_ok : checkTreeNode 12 85 13 [2,1,12,5,9,10,8,0,6,7,4] [] [] t180125 = true := by
  decide +kernel
def t180124 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t180124_ok : checkTreeNode 12 85 13 [2,1,0,5,9,10,8,0,6,7,4] [12] [] t180124 = true := by
  decide +kernel
def t148366 : CertTree := (.branch false t180130 [(2,t180131),(6,t180132)])
theorem t148366_ok : checkTreeNode 12 85 12 [2,1,0,5,10,9,0,8,6,7,4] [] [] t148366 = true := by
  dsimp only [t148366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180130_ok,t180131_ok,t180132_ok]
  decide +kernel
def t148365 : CertTree := (.branch false t180127 [(2,t180128),(5,t180129)])
theorem t148365_ok : checkTreeNode 12 85 12 [2,1,0,5,9,0,8,10,6,7,4] [] [] t148365 = true := by
  dsimp only [t148365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180127_ok,t180128_ok,t180129_ok]
  decide +kernel
def t148364 : CertTree := (.branch false t180124 [(2,t180125),(7,t180126)])
theorem t148364_ok : checkTreeNode 12 85 12 [2,1,0,5,9,10,8,0,6,7,4] [] [] t148364 = true := by
  dsimp only [t148364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180124_ok,t180125_ok,t180126_ok]
  decide +kernel
def t148363 : CertTree := (.conflictDup 6 8 8 11)
theorem t148363_ok : checkTreeNode 12 85 12 [2,1,0,5,10,9,7,11,6,8,4] [] [] t148363 = true := by
  decide +kernel
def t148362 : CertTree := (.conflictDup 1 3 9 11)
theorem t148362_ok : checkTreeNode 12 85 12 [2,1,11,5,10,9,7,0,6,8,4] [] [] t148362 = true := by
  decide +kernel
def t148361 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148361_ok : checkTreeNode 12 85 12 [2,1,0,5,10,9,7,0,6,8,4] [11] [] t148361 = true := by
  decide +kernel
def t148360 : CertTree := (.conflictDup 4 6 7 9)
theorem t148360_ok : checkTreeNode 12 85 12 [2,1,0,5,10,7,9,11,6,8,4] [] [] t148360 = true := by
  decide +kernel
def t148359 : CertTree := (.conflictDup 1 3 9 11)
theorem t148359_ok : checkTreeNode 12 85 12 [2,1,11,5,10,7,9,0,6,8,4] [] [] t148359 = true := by
  decide +kernel
def t148358 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148358_ok : checkTreeNode 12 85 12 [2,1,0,5,10,7,9,0,6,8,4] [11] [] t148358 = true := by
  decide +kernel
def t148357 : CertTree := (.conflictDup 6 8 8 11)
theorem t148357_ok : checkTreeNode 12 85 12 [2,1,0,5,7,10,11,8,6,9,4] [] [] t148357 = true := by
  decide +kernel
def t148356 : CertTree := (.conflictDup 0 4 8 11)
theorem t148356_ok : checkTreeNode 12 85 12 [2,1,11,5,7,10,0,8,6,9,4] [] [] t148356 = true := by
  decide +kernel
def t148355 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t148355_ok : checkTreeNode 12 85 12 [2,1,0,5,7,10,0,8,6,9,4] [11] [] t148355 = true := by
  decide +kernel
def t148354 : CertTree := (.conflictDup 6 8 8 11)
theorem t148354_ok : checkTreeNode 12 85 12 [2,1,0,5,7,10,8,11,6,9,4] [] [] t148354 = true := by
  decide +kernel
def t148353 : CertTree := (.conflictDup 0 4 8 11)
theorem t148353_ok : checkTreeNode 12 85 12 [2,1,11,5,7,10,8,0,6,9,4] [] [] t148353 = true := by
  decide +kernel
def t148352 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t148352_ok : checkTreeNode 12 85 12 [2,1,0,5,7,10,8,0,6,9,4] [11] [] t148352 = true := by
  decide +kernel
def t108845 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t108845_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,10,8,6,7,4] [] [] t108845 = true := by
  decide +kernel
def t108844 : CertTree := (.advance 9 11 t148366)
theorem t108844_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,0,8,6,7,4] [] [] t108844 = true := by
  dsimp only [t108844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148366_ok]
  decide +kernel
def t108843 : CertTree := (.conflictDup 1 3 9 11)
theorem t108843_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,0,8,6,7,4] [] [] t108843 = true := by
  decide +kernel
def t108842 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108842_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,0,8,6,7,4] [10] [] t108842 = true := by
  decide +kernel
def t108841 : CertTree := (.advance 9 11 t148365)
theorem t108841_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,8,10,6,7,4] [] [] t108841 = true := by
  dsimp only [t108841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148365_ok]
  decide +kernel
def t108840 : CertTree := (.advance 9 11 t148364)
theorem t108840_ok : checkTreeNode 12 85 11 [2,1,0,5,9,10,8,0,6,7,4] [] [] t108840 = true := by
  dsimp only [t108840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148364_ok]
  decide +kernel
def t108839 : CertTree := (.conflictDup 1 3 9 11)
theorem t108839_ok : checkTreeNode 12 85 11 [2,1,10,5,9,0,8,0,6,7,4] [] [] t108839 = true := by
  decide +kernel
def t108838 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108838_ok : checkTreeNode 12 85 11 [2,1,0,5,9,0,8,0,6,7,4] [10] [] t108838 = true := by
  decide +kernel
def t108837 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t108837_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,10,9,6,7,4] [] [] t108837 = true := by
  decide +kernel
def t108836 : CertTree := (.conflictDup 3 5 7 9)
theorem t108836_ok : checkTreeNode 12 85 11 [2,1,0,5,10,8,0,9,6,7,4] [] [] t108836 = true := by
  decide +kernel
def t108835 : CertTree := (.conflictDup 1 3 9 11)
theorem t108835_ok : checkTreeNode 12 85 11 [2,1,10,5,0,8,0,9,6,7,4] [] [] t108835 = true := by
  decide +kernel
def t108834 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108834_ok : checkTreeNode 12 85 11 [2,1,0,5,0,8,0,9,6,7,4] [10] [] t108834 = true := by
  decide +kernel
def t108833 : CertTree := (.conflictDup 3 5 9 11)
theorem t108833_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,7,6,10,4] [] [] t108833 = true := by
  decide +kernel
def t108832 : CertTree := (.conflictDup 4 6 6 8)
theorem t108832_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,10,7,6,0,4] [] [] t108832 = true := by
  decide +kernel
def t108831 : CertTree := (.conflictDup 0 3 7 9)
theorem t108831_ok : checkTreeNode 12 85 11 [2,1,10,5,9,8,0,7,6,0,4] [] [] t108831 = true := by
  decide +kernel
def t108830 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t108830_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,0,7,6,0,4] [10] [] t108830 = true := by
  decide +kernel
def t108829 : CertTree := (.conflictDup 5 7 7 9)
theorem t108829_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,10,6,8,4] [] [] t108829 = true := by
  decide +kernel
def t108828 : CertTree := (.branch false t148361 [(2,t148362),(7,t148363)])
theorem t108828_ok : checkTreeNode 12 85 11 [2,1,0,5,10,9,7,0,6,8,4] [] [] t108828 = true := by
  dsimp only [t108828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148361_ok,t148362_ok,t148363_ok]
  decide +kernel
def t108827 : CertTree := (.conflictDup 0 4 8 11)
theorem t108827_ok : checkTreeNode 12 85 11 [2,1,10,5,0,9,7,0,6,8,4] [] [] t108827 = true := by
  decide +kernel
def t108826 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108826_ok : checkTreeNode 12 85 11 [2,1,0,5,0,9,7,0,6,8,4] [10] [] t108826 = true := by
  decide +kernel
def t108825 : CertTree := (.conflictDup 3 5 9 11)
theorem t108825_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,7,0,6,10,4] [] [] t108825 = true := by
  decide +kernel
def t108824 : CertTree := (.conflictDup 4 6 6 8)
theorem t108824_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,7,10,6,0,4] [] [] t108824 = true := by
  decide +kernel
def t108823 : CertTree := (.conflictDup 2 4 5 7)
theorem t108823_ok : checkTreeNode 12 85 11 [2,1,10,5,9,8,7,0,6,0,4] [] [] t108823 = true := by
  decide +kernel
def t108822 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108822_ok : checkTreeNode 12 85 11 [2,1,0,5,9,8,7,0,6,0,4] [10] [] t108822 = true := by
  decide +kernel
def t108821 : CertTree := (.conflictDup 5 7 8 10)
theorem t108821_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,7,0,6,10,4] [] [] t108821 = true := by
  decide +kernel
def t108820 : CertTree := (.conflictDup 5 7 7 9)
theorem t108820_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,7,10,6,0,4] [] [] t108820 = true := by
  decide +kernel
def t108819 : CertTree := (.conflictDup 1 4 5 7)
theorem t108819_ok : checkTreeNode 12 85 11 [2,1,10,5,8,9,7,0,6,0,4] [] [] t108819 = true := by
  decide +kernel
def t108818 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108818_ok : checkTreeNode 12 85 11 [2,1,0,5,8,9,7,0,6,0,4] [10] [] t108818 = true := by
  decide +kernel
def t108817 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t108817_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,10,9,6,8,4] [] [] t108817 = true := by
  decide +kernel
def t108816 : CertTree := (.conflictDup 3 5 7 9)
theorem t108816_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,0,9,6,8,4] [] [] t108816 = true := by
  decide +kernel
def t108815 : CertTree := (.conflictDup 0 4 8 11)
theorem t108815_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,0,9,6,8,4] [] [] t108815 = true := by
  decide +kernel
def t108814 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108814_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,0,9,6,8,4] [10] [] t108814 = true := by
  decide +kernel
def t108813 : CertTree := (.conflictDup 5 7 7 9)
theorem t108813_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,10,6,8,4] [] [] t108813 = true := by
  decide +kernel
def t108812 : CertTree := (.branch false t148358 [(2,t148359),(7,t148360)])
theorem t108812_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,9,0,6,8,4] [] [] t108812 = true := by
  dsimp only [t108812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148358_ok,t148359_ok,t148360_ok]
  decide +kernel
def t108811 : CertTree := (.conflictDup 0 4 8 11)
theorem t108811_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,9,0,6,8,4] [] [] t108811 = true := by
  decide +kernel
def t108810 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t108810_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,9,0,6,8,4] [10] [] t108810 = true := by
  decide +kernel
def t108809 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t108809_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,10,8,6,9,4] [] [] t108809 = true := by
  decide +kernel
def t108808 : CertTree := (.conflictDup 3 5 8 10)
theorem t108808_ok : checkTreeNode 12 85 11 [2,1,0,5,10,7,0,8,6,9,4] [] [] t108808 = true := by
  decide +kernel
def t108807 : CertTree := (.conflictDup 0 3 9 11)
theorem t108807_ok : checkTreeNode 12 85 11 [2,1,10,5,0,7,0,8,6,9,4] [] [] t108807 = true := by
  decide +kernel
def t108806 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t108806_ok : checkTreeNode 12 85 11 [2,1,0,5,0,7,0,8,6,9,4] [10] [] t108806 = true := by
  decide +kernel
def t108805 : CertTree := (.conflictDup 3 5 9 11)
theorem t108805_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,8,0,6,10,4] [] [] t108805 = true := by
  decide +kernel
def t108804 : CertTree := (.conflictDup 4 6 7 9)
theorem t108804_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,8,10,6,0,4] [] [] t108804 = true := by
  decide +kernel
def t108803 : CertTree := (.conflictDup 2 4 5 7)
theorem t108803_ok : checkTreeNode 12 85 11 [2,1,10,5,9,7,8,0,6,0,4] [] [] t108803 = true := by
  decide +kernel
def t108802 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108802_ok : checkTreeNode 12 85 11 [2,1,0,5,9,7,8,0,6,0,4] [10] [] t108802 = true := by
  decide +kernel
def t108801 : CertTree := (.conflictDup 3 6 8 11)
theorem t108801_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,9,0,6,10,4] [] [] t108801 = true := by
  decide +kernel
def t108800 : CertTree := (.conflictDup 5 7 7 9)
theorem t108800_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,9,10,6,0,4] [] [] t108800 = true := by
  decide +kernel
def t108799 : CertTree := (.conflictDup 1 4 5 7)
theorem t108799_ok : checkTreeNode 12 85 11 [2,1,10,5,8,7,9,0,6,0,4] [] [] t108799 = true := by
  decide +kernel
def t108798 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t108798_ok : checkTreeNode 12 85 11 [2,1,0,5,8,7,9,0,6,0,4] [10] [] t108798 = true := by
  decide +kernel
def t108797 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t108797_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,10,8,6,9,4] [] [] t108797 = true := by
  decide +kernel
def t108796 : CertTree := (.branch false t148355 [(2,t148356),(6,t148357)])
theorem t108796_ok : checkTreeNode 12 85 11 [2,1,0,5,7,10,0,8,6,9,4] [] [] t108796 = true := by
  dsimp only [t108796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148355_ok,t148356_ok,t148357_ok]
  decide +kernel
def t108795 : CertTree := (.conflictDup 0 3 9 11)
theorem t108795_ok : checkTreeNode 12 85 11 [2,1,10,5,7,0,0,8,6,9,4] [] [] t108795 = true := by
  decide +kernel
def t108794 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t108794_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,0,8,6,9,4] [10] [] t108794 = true := by
  decide +kernel
def t108793 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t108793_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,8,10,6,9,4] [] [] t108793 = true := by
  decide +kernel
def t108792 : CertTree := (.branch false t148352 [(2,t148353),(7,t148354)])
theorem t108792_ok : checkTreeNode 12 85 11 [2,1,0,5,7,10,8,0,6,9,4] [] [] t108792 = true := by
  dsimp only [t108792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148352_ok,t148353_ok,t148354_ok]
  decide +kernel
def t108791 : CertTree := (.conflictDup 0 3 9 11)
theorem t108791_ok : checkTreeNode 12 85 11 [2,1,10,5,7,0,8,0,6,9,4] [] [] t108791 = true := by
  decide +kernel
def t108790 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t108790_ok : checkTreeNode 12 85 11 [2,1,0,5,7,0,8,0,6,9,4] [10] [] t108790 = true := by
  decide +kernel
def t70796 : CertTree := (.conflictDup 6 8 8 11)
theorem t70796_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,9,8,6,7,4] [] [] t70796 = true := by
  decide +kernel
def t70795 : CertTree := (.branch false t108842 [(2,t108843),(4,t108844),(6,t108845)])
theorem t70795_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,0,8,6,7,4] [] [] t70795 = true := by
  dsimp only [t70795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108842_ok,t108843_ok,t108844_ok,t108845_ok]
  decide +kernel
def t70794 : CertTree := (.conflictDup 3 5 7 9)
theorem t70794_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,0,8,6,7,4] [] [] t70794 = true := by
  decide +kernel
def t70793 : CertTree := (.conflictDup 0 4 8 11)
theorem t70793_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,0,8,6,7,4] [] [] t70793 = true := by
  decide +kernel
def t70792 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t70792_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,0,8,6,7,4] [9] [] t70792 = true := by
  decide +kernel
def t70791 : CertTree := (.conflictDup 6 8 8 11)
theorem t70791_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,9,6,7,4] [] [] t70791 = true := by
  decide +kernel
def t70790 : CertTree := (.conflictDup 5 7 8 11)
theorem t70790_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,8,0,6,7,4] [] [] t70790 = true := by
  decide +kernel
def t70789 : CertTree := (.branch false t108838 [(2,t108839),(5,t108840),(7,t108841)])
theorem t70789_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,8,0,6,7,4] [] [] t70789 = true := by
  dsimp only [t70789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108838_ok,t108839_ok,t108840_ok,t108841_ok]
  decide +kernel
def t70788 : CertTree := (.conflictDup 0 4 8 11)
theorem t70788_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,8,0,6,7,4] [] [] t70788 = true := by
  decide +kernel
def t70787 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70787_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,8,0,6,7,4] [9] [] t70787 = true := by
  decide +kernel
def t70786 : CertTree := (.branch false t108834 [(2,t108835),(4,t108836),(6,t108837)])
theorem t70786_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,9,6,7,4] [] [] t70786 = true := by
  dsimp only [t70786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108834_ok,t108835_ok,t108836_ok,t108837_ok]
  decide +kernel
def t70785 : CertTree := (.conflictDup 5 7 8 11)
theorem t70785_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,0,6,7,4] [] [] t70785 = true := by
  decide +kernel
def t70784 : CertTree := (.conflictDup 4 6 8 11)
theorem t70784_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,0,6,7,4] [] [] t70784 = true := by
  decide +kernel
def t70783 : CertTree := (.conflictDup 0 4 8 11)
theorem t70783_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,0,6,7,4] [] [] t70783 = true := by
  decide +kernel
def t70782 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70782_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,0,6,7,4] [9] [] t70782 = true := by
  decide +kernel
def t70781 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t70781_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,9,7,6,8,4] [] [] t70781 = true := by
  decide +kernel
def t70780 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t70780_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,0,7,6,8,4] [] [] t70780 = true := by
  decide +kernel
def t70779 : CertTree := (.conflictDup 3 5 8 10)
theorem t70779_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,0,7,6,8,4] [] [] t70779 = true := by
  decide +kernel
def t70778 : CertTree := (.conflictDup 0 3 9 11)
theorem t70778_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,0,7,6,8,4] [] [] t70778 = true := by
  decide +kernel
def t70777 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t70777_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,0,7,6,8,4] [9] [] t70777 = true := by
  decide +kernel
def t70776 : CertTree := (.conflictDup 7 9 9 11)
theorem t70776_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,7,6,9,4] [] [] t70776 = true := by
  decide +kernel
def t70775 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70775_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,9,7,6,0,4] [] [] t70775 = true := by
  decide +kernel
def t70774 : CertTree := (.branch false t108830 [(2,t108831),(6,t108832),(9,t108833)])
theorem t70774_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,0,7,6,0,4] [] [] t70774 = true := by
  dsimp only [t70774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108830_ok,t108831_ok,t108832_ok,t108833_ok]
  decide +kernel
def t70773 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t70773_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,0,7,6,0,4] [] [] t70773 = true := by
  decide +kernel
def t70772 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t70772_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,0,7,6,0,4] [9] [] t70772 = true := by
  decide +kernel
def t70771 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t70771_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,9,6,8,4] [] [] t70771 = true := by
  decide +kernel
def t70770 : CertTree := (.branch false t108826 [(2,t108827),(4,t108828),(7,t108829)])
theorem t70770_ok : checkTreeNode 12 85 10 [2,1,0,5,0,9,7,0,6,8,4] [] [] t70770 = true := by
  dsimp only [t70770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108826_ok,t108827_ok,t108828_ok,t108829_ok]
  decide +kernel
def t70769 : CertTree := (.conflictDup 3 5 8 10)
theorem t70769_ok : checkTreeNode 12 85 10 [2,1,0,5,9,0,7,0,6,8,4] [] [] t70769 = true := by
  decide +kernel
def t70768 : CertTree := (.conflictDup 0 3 9 11)
theorem t70768_ok : checkTreeNode 12 85 10 [2,1,9,5,0,0,7,0,6,8,4] [] [] t70768 = true := by
  decide +kernel
def t70767 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t70767_ok : checkTreeNode 12 85 10 [2,1,0,5,0,0,7,0,6,8,4] [9] [] t70767 = true := by
  decide +kernel
def t70766 : CertTree := (.conflictDup 5 7 8 10)
theorem t70766_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,0,6,9,4] [] [] t70766 = true := by
  decide +kernel
def t70765 : CertTree := (.conflictDup 5 7 7 9)
theorem t70765_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,9,6,0,4] [] [] t70765 = true := by
  decide +kernel
def t70764 : CertTree := (.branch false t108822 [(2,t108823),(7,t108824),(9,t108825)])
theorem t70764_ok : checkTreeNode 12 85 10 [2,1,0,5,9,8,7,0,6,0,4] [] [] t70764 = true := by
  dsimp only [t70764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108822_ok,t108823_ok,t108824_ok,t108825_ok]
  decide +kernel
def t70763 : CertTree := (.conflictDup 1 4 5 7)
theorem t70763_ok : checkTreeNode 12 85 10 [2,1,9,5,0,8,7,0,6,0,4] [] [] t70763 = true := by
  decide +kernel
def t70762 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70762_ok : checkTreeNode 12 85 10 [2,1,0,5,0,8,7,0,6,0,4] [9] [] t70762 = true := by
  decide +kernel
def t70761 : CertTree := (.conflictDup 3 5 9 11)
theorem t70761_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,7,0,6,9,4] [] [] t70761 = true := by
  decide +kernel
def t70760 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70760_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,7,9,6,0,4] [] [] t70760 = true := by
  decide +kernel
def t70759 : CertTree := (.branch false t108818 [(2,t108819),(7,t108820),(9,t108821)])
theorem t70759_ok : checkTreeNode 12 85 10 [2,1,0,5,8,9,7,0,6,0,4] [] [] t70759 = true := by
  dsimp only [t70759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108818_ok,t108819_ok,t108820_ok,t108821_ok]
  decide +kernel
def t70758 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t70758_ok : checkTreeNode 12 85 10 [2,1,9,5,8,0,7,0,6,0,4] [] [] t70758 = true := by
  decide +kernel
def t70757 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t70757_ok : checkTreeNode 12 85 10 [2,1,0,5,8,0,7,0,6,0,4] [9] [] t70757 = true := by
  decide +kernel
def t70756 : CertTree := (.branch false t108814 [(2,t108815),(4,t108816),(6,t108817)])
theorem t70756_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,9,6,8,4] [] [] t70756 = true := by
  dsimp only [t70756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108814_ok,t108815_ok,t108816_ok,t108817_ok]
  decide +kernel
def t70755 : CertTree := (.branch false t108810 [(2,t108811),(4,t108812),(7,t108813)])
theorem t70755_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,0,6,8,4] [] [] t70755 = true := by
  dsimp only [t70755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108810_ok,t108811_ok,t108812_ok,t108813_ok]
  decide +kernel
def t70754 : CertTree := (.conflictDup 3 5 8 10)
theorem t70754_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,0,6,8,4] [] [] t70754 = true := by
  decide +kernel
def t70753 : CertTree := (.conflictDup 0 3 9 11)
theorem t70753_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,0,6,8,4] [] [] t70753 = true := by
  decide +kernel
def t70752 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t70752_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,0,6,8,4] [9] [] t70752 = true := by
  decide +kernel
def t70751 : CertTree := (.branch false t108806 [(2,t108807),(4,t108808),(6,t108809)])
theorem t70751_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,8,6,9,4] [] [] t70751 = true := by
  dsimp only [t70751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108806_ok,t108807_ok,t108808_ok,t108809_ok]
  decide +kernel
def t70750 : CertTree := (.dual 16 [(1,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t70750_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,9,8,6,0,4] [] [] t70750 = true := by
  decide +kernel
def t70749 : CertTree := (.conflictDup 3 5 7 9)
theorem t70749_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,0,8,6,0,4] [] [] t70749 = true := by
  decide +kernel
def t70748 : CertTree := (.conflictDup 2 4 7 9)
theorem t70748_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,0,8,6,0,4] [] [] t70748 = true := by
  decide +kernel
def t70747 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t70747_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,0,8,6,0,4] [9] [] t70747 = true := by
  decide +kernel
def t70746 : CertTree := (.conflictDup 5 7 8 10)
theorem t70746_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,0,6,9,4] [] [] t70746 = true := by
  decide +kernel
def t70745 : CertTree := (.conflictDup 5 7 7 9)
theorem t70745_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,9,6,0,4] [] [] t70745 = true := by
  decide +kernel
def t70744 : CertTree := (.branch false t108802 [(2,t108803),(7,t108804),(9,t108805)])
theorem t70744_ok : checkTreeNode 12 85 10 [2,1,0,5,9,7,8,0,6,0,4] [] [] t70744 = true := by
  dsimp only [t70744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108802_ok,t108803_ok,t108804_ok,t108805_ok]
  decide +kernel
def t70743 : CertTree := (.conflictDup 1 4 5 7)
theorem t70743_ok : checkTreeNode 12 85 10 [2,1,9,5,0,7,8,0,6,0,4] [] [] t70743 = true := by
  decide +kernel
def t70742 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t70742_ok : checkTreeNode 12 85 10 [2,1,0,5,0,7,8,0,6,0,4] [9] [] t70742 = true := by
  decide +kernel
def t70741 : CertTree := (.conflictDup 3 5 9 11)
theorem t70741_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,0,6,9,4] [] [] t70741 = true := by
  decide +kernel
def t70740 : CertTree := (.conflictDup 4 6 7 9)
theorem t70740_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,9,6,0,4] [] [] t70740 = true := by
  decide +kernel
def t70739 : CertTree := (.branch false t108798 [(2,t108799),(7,t108800),(9,t108801)])
theorem t70739_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,9,0,6,0,4] [] [] t70739 = true := by
  dsimp only [t70739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108798_ok,t108799_ok,t108800_ok,t108801_ok]
  decide +kernel
def t70738 : CertTree := (.conflictDup 1 4 4 6)
theorem t70738_ok : checkTreeNode 12 85 10 [2,1,9,5,8,7,0,0,6,0,4] [] [] t70738 = true := by
  decide +kernel
def t70737 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t70737_ok : checkTreeNode 12 85 10 [2,1,0,5,8,7,0,0,6,0,4] [9] [] t70737 = true := by
  decide +kernel
def t70736 : CertTree := (.branch false t108794 [(2,t108795),(5,t108796),(6,t108797)])
theorem t70736_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,0,8,6,9,4] [] [] t70736 = true := by
  dsimp only [t70736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108794_ok,t108795_ok,t108796_ok,t108797_ok]
  decide +kernel
def t70735 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70735_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,9,8,6,0,4] [] [] t70735 = true := by
  decide +kernel
def t70734 : CertTree := (.dual 10000 [(741,p 0xb96a48b520a92730839439c82c518828c2),(370,p 0xb96a48b520990730739439c82c518828c2)] [])
theorem t70734_ok : checkTreeNode 12 85 10 [2,1,0,5,7,9,0,8,6,0,4] [] [] t70734 = true := by
  decide +kernel
def t70733 : CertTree := (.conflictDup 2 4 7 9)
theorem t70733_ok : checkTreeNode 12 85 10 [2,1,9,5,7,0,0,8,6,0,4] [] [] t70733 = true := by
  decide +kernel
def t70732 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t70732_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,0,8,6,0,4] [9] [] t70732 = true := by
  decide +kernel
def t70731 : CertTree := (.branch false t108790 [(2,t108791),(5,t108792),(7,t108793)])
theorem t70731_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,8,0,6,9,4] [] [] t70731 = true := by
  dsimp only [t70731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108790_ok,t108791_ok,t108792_ok,t108793_ok]
  decide +kernel
def t70730 : CertTree := (.dual 10000 [(833,p 0xb96a48b5205a8e4c831439882c518828c2),(278,p 0xb96a48b5205a8e4c731439882c518828c2),(278,p 0x5cb524318c)] [])
theorem t70730_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,8,9,6,0,4] [] [] t70730 = true := by
  decide +kernel
def t70729 : CertTree := (.dual 10000 [(741,p 0x5cb524b948389418420a2c518828c2),(370,p 0x2e5a925c941c420c2c518828c2)] [])
theorem t70729_ok : checkTreeNode 12 85 10 [2,1,0,5,7,9,8,0,6,0,4] [] [] t70729 = true := by
  decide +kernel
def t70728 : CertTree := (.conflictDup 0 3 3 5)
theorem t70728_ok : checkTreeNode 12 85 10 [2,1,9,5,7,0,8,0,6,0,4] [] [] t70728 = true := by
  decide +kernel
def t70727 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t70727_ok : checkTreeNode 12 85 10 [2,1,0,5,7,0,8,0,6,0,4] [9] [] t70727 = true := by
  decide +kernel
def t70726 : CertTree := (.conflictDup 4 6 8 10)
theorem t70726_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,0,0,6,9,4] [] [] t70726 = true := by
  decide +kernel
def t70725 : CertTree := (.conflictDup 4 6 7 9)
theorem t70725_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,0,9,6,0,4] [] [] t70725 = true := by
  decide +kernel
def t70724 : CertTree := (.dual 9998 [(556,p 0xb96a4972d07128309414420834618830c2),(277,p 0x5cb524b948389418420a34618830c2)] [])
theorem t70724_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,9,0,6,0,4] [] [] t70724 = true := by
  decide +kernel
def t70723 : CertTree := (.conflictDup 1 4 4 6)
theorem t70723_ok : checkTreeNode 12 85 10 [2,1,9,5,7,8,0,0,6,0,4] [] [] t70723 = true := by
  decide +kernel
def t70722 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t70722_ok : checkTreeNode 12 85 10 [2,1,0,5,7,8,0,0,6,0,4] [9] [] t70722 = true := by
  decide +kernel
def t38055 : CertTree := (.branch false t70792 [(2,t70793),(4,t70794),(5,t70795),(6,t70796)])
theorem t38055_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,8,6,7,4] [] [] t38055 = true := by
  dsimp only [t38055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70792_ok,t70793_ok,t70794_ok,t70795_ok,t70796_ok]
  decide +kernel
def t38054 : CertTree := (.branch false t70787 [(2,t70788),(4,t70789),(5,t70790),(7,t70791)])
theorem t38054_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,0,6,7,4] [] [] t38054 = true := by
  dsimp only [t38054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70787_ok,t70788_ok,t70789_ok,t70790_ok,t70791_ok]
  decide +kernel
def t38053 : CertTree := (.branch false t70782 [(2,t70783),(4,t70784),(6,t70785),(7,t70786)])
theorem t38053_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,0,6,7,4] [] [] t38053 = true := by
  dsimp only [t38053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70782_ok,t70783_ok,t70784_ok,t70785_ok,t70786_ok]
  decide +kernel
def t38052 : CertTree := (.conflictDup 3 5 8 10)
theorem t38052_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,0,6,7,4] [] [] t38052 = true := by
  decide +kernel
def t38051 : CertTree := (.conflictDup 0 3 9 11)
theorem t38051_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,0,6,7,4] [] [] t38051 = true := by
  decide +kernel
def t38050 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t38050_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,0,6,7,4] [8] [] t38050 = true := by
  decide +kernel
def t38049 : CertTree := (.branch false t70777 [(2,t70778),(4,t70779),(5,t70780),(6,t70781)])
theorem t38049_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,7,6,8,4] [] [] t38049 = true := by
  dsimp only [t38049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70777_ok,t70778_ok,t70779_ok,t70780_ok,t70781_ok]
  decide +kernel
def t38048 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38048_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,8,7,6,0,4] [] [] t38048 = true := by
  decide +kernel
def t38047 : CertTree := (.branch false t70772 [(2,t70773),(4,t70774),(6,t70775),(9,t70776)])
theorem t38047_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,0,7,6,0,4] [] [] t38047 = true := by
  dsimp only [t38047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70772_ok,t70773_ok,t70774_ok,t70775_ok,t70776_ok]
  decide +kernel
def t38046 : CertTree := (.conflictDup 3 5 7 9)
theorem t38046_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,0,7,6,0,4] [] [] t38046 = true := by
  decide +kernel
def t38045 : CertTree := (.conflictDup 2 4 7 9)
theorem t38045_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,0,7,6,0,4] [] [] t38045 = true := by
  decide +kernel
def t38044 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t38044_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,0,7,6,0,4] [8] [] t38044 = true := by
  decide +kernel
def t38043 : CertTree := (.branch false t70767 [(2,t70768),(4,t70769),(5,t70770),(7,t70771)])
theorem t38043_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,0,6,8,4] [] [] t38043 = true := by
  dsimp only [t38043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70767_ok,t70768_ok,t70769_ok,t70770_ok,t70771_ok]
  decide +kernel
def t38042 : CertTree := (.dual 9 [(1,p 0x172d4916a40b51c99e39482c518828c2)] [])
theorem t38042_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,8,6,0,4] [] [] t38042 = true := by
  decide +kernel
def t38041 : CertTree := (.branch false t70762 [(2,t70763),(4,t70764),(7,t70765),(9,t70766)])
theorem t38041_ok : checkTreeNode 12 85 9 [2,1,0,5,0,8,7,0,6,0,4] [] [] t38041 = true := by
  dsimp only [t38041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70762_ok,t70763_ok,t70764_ok,t70765_ok,t70766_ok]
  decide +kernel
def t38040 : CertTree := (.branch false t70757 [(2,t70758),(5,t70759),(7,t70760),(9,t70761)])
theorem t38040_ok : checkTreeNode 12 85 9 [2,1,0,5,8,0,7,0,6,0,4] [] [] t38040 = true := by
  dsimp only [t38040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70757_ok,t70758_ok,t70759_ok,t70760_ok,t70761_ok]
  decide +kernel
def t38039 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t38039_ok : checkTreeNode 12 85 9 [2,1,8,5,0,0,7,0,6,0,4] [] [] t38039 = true := by
  decide +kernel
def t38038 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t38038_ok : checkTreeNode 12 85 9 [2,1,0,5,0,0,7,0,6,0,4] [8] [] t38038 = true := by
  decide +kernel
def t38037 : CertTree := (.branch false t70752 [(2,t70753),(4,t70754),(6,t70755),(7,t70756)])
theorem t38037_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,0,6,8,4] [] [] t38037 = true := by
  dsimp only [t38037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70752_ok,t70753_ok,t70754_ok,t70755_ok,t70756_ok]
  decide +kernel
def t38036 : CertTree := (.branch false t70747 [(2,t70748),(4,t70749),(6,t70750),(9,t70751)])
theorem t38036_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,8,6,0,4] [] [] t38036 = true := by
  dsimp only [t38036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70747_ok,t70748_ok,t70749_ok,t70750_ok,t70751_ok]
  decide +kernel
def t38035 : CertTree := (.branch false t70742 [(2,t70743),(4,t70744),(7,t70745),(9,t70746)])
theorem t38035_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,8,0,6,0,4] [] [] t38035 = true := by
  dsimp only [t38035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70742_ok,t70743_ok,t70744_ok,t70745_ok,t70746_ok]
  decide +kernel
def t38034 : CertTree := (.branch false t70737 [(2,t70738),(6,t70739),(7,t70740),(9,t70741)])
theorem t38034_ok : checkTreeNode 12 85 9 [2,1,0,5,8,7,0,0,6,0,4] [] [] t38034 = true := by
  dsimp only [t38034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70737_ok,t70738_ok,t70739_ok,t70740_ok,t70741_ok]
  decide +kernel
def t38033 : CertTree := (.dual 48 [(2,p 0x172d492eb9273111ca40c51852882942),(1,p 0x5cb524ba641cc3c62902946),(2,p 0x2e5a925d120e61e3148),(3,p 0x2e5a924511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t38033_ok : checkTreeNode 12 85 9 [2,1,8,5,0,7,0,0,6,0,4] [] [] t38033 = true := by
  decide +kernel
def t38032 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t38032_ok : checkTreeNode 12 85 9 [2,1,0,5,0,7,0,0,6,0,4] [8] [] t38032 = true := by
  decide +kernel
def t38031 : CertTree := (.conflictDup 3 5 9 11)
theorem t38031_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,0,6,8,4] [] [] t38031 = true := by
  decide +kernel
def t38030 : CertTree := (.branch false t70732 [(2,t70733),(5,t70734),(6,t70735),(9,t70736)])
theorem t38030_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,8,6,0,4] [] [] t38030 = true := by
  dsimp only [t38030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70732_ok,t70733_ok,t70734_ok,t70735_ok,t70736_ok]
  decide +kernel
def t38029 : CertTree := (.branch false t70727 [(2,t70728),(5,t70729),(7,t70730),(9,t70731)])
theorem t38029_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,8,0,6,0,4] [] [] t38029 = true := by
  dsimp only [t38029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70727_ok,t70728_ok,t70729_ok,t70730_ok,t70731_ok]
  decide +kernel
def t38028 : CertTree := (.branch false t70722 [(2,t70723),(6,t70724),(7,t70725),(9,t70726)])
theorem t38028_ok : checkTreeNode 12 85 9 [2,1,0,5,7,8,0,0,6,0,4] [] [] t38028 = true := by
  dsimp only [t38028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70722_ok,t70723_ok,t70724_ok,t70725_ok,t70726_ok]
  decide +kernel
def t38027 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t38027_ok : checkTreeNode 12 85 9 [2,1,8,5,7,0,0,0,6,0,4] [] [] t38027 = true := by
  decide +kernel
def t38026 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t38026_ok : checkTreeNode 12 85 9 [2,1,0,5,7,0,0,0,6,0,4] [8] [] t38026 = true := by
  decide +kernel
def t19077 : CertTree := (.branch false t38050 [(2,t38051),(4,t38052),(5,t38053),(6,t38054),(7,t38055)])
theorem t19077_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,0,6,7,4] [] [] t19077 = true := by
  dsimp only [t19077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38050_ok,t38051_ok,t38052_ok,t38053_ok,t38054_ok,t38055_ok]
  decide +kernel
def t19076 : CertTree := (.branch false t38044 [(2,t38045),(4,t38046),(5,t38047),(6,t38048),(9,t38049)])
theorem t19076_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,7,6,0,4] [] [] t19076 = true := by
  dsimp only [t19076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38044_ok,t38045_ok,t38046_ok,t38047_ok,t38048_ok,t38049_ok]
  decide +kernel
def t19075 : CertTree := (.branch false t38038 [(2,t38039),(4,t38040),(5,t38041),(7,t38042),(9,t38043)])
theorem t19075_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,7,0,6,0,4] [] [] t19075 = true := by
  dsimp only [t19075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38038_ok,t38039_ok,t38040_ok,t38041_ok,t38042_ok,t38043_ok]
  decide +kernel
def t19074 : CertTree := (.branch false t38032 [(2,t38033),(4,t38034),(6,t38035),(7,t38036),(9,t38037)])
theorem t19074_ok : checkTreeNode 12 85 8 [2,1,0,5,0,7,0,0,6,0,4] [] [] t19074 = true := by
  dsimp only [t19074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38032_ok,t38033_ok,t38034_ok,t38035_ok,t38036_ok,t38037_ok]
  decide +kernel
def t19073 : CertTree := (.branch false t38026 [(2,t38027),(5,t38028),(6,t38029),(7,t38030),(9,t38031)])
theorem t19073_ok : checkTreeNode 12 85 8 [2,1,0,5,7,0,0,0,6,0,4] [] [] t19073 = true := by
  dsimp only [t19073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38026_ok,t38027_ok,t38028_ok,t38029_ok,t38030_ok,t38031_ok]
  decide +kernel
def t19072 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19072_ok : checkTreeNode 12 85 8 [2,1,7,5,0,0,0,0,6,0,4] [] [] t19072 = true := by
  decide +kernel
def t19071 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19071_ok : checkTreeNode 12 85 8 [2,1,0,5,0,0,0,0,6,0,4] [7] [] t19071 = true := by
  decide +kernel
def t8853 : CertTree := (.dual 10000 [(385,p 0x5d75d344731468a41852082902),(384,p 0x5d74d344731468a41852082902),(3077,p 0x174d13c63182108),(2308,p 0x2689e318c)] [])
theorem t8853_ok : checkTreeNode 12 85 7 [2,1,6,0,5,0,0,0,0,0,4] [] [] t8853 = true := by
  decide +kernel
def t8852 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t8852_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,0,0,4] [6] [] t8852 = true := by
  decide +kernel
def t8850 : CertTree := (.branch false t19071 [(2,t19072),(4,t19073),(5,t19074),(6,t19075),(7,t19076),(9,t19077)])
theorem t8850_ok : checkTreeNode 12 85 7 [2,1,0,5,0,0,0,0,6,0,4] [] [] t8850 = true := by
  dsimp only [t8850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19071_ok,t19072_ok,t19073_ok,t19074_ok,t19075_ok,t19076_ok,t19077_ok]
  decide +kernel
end Pure12L85
