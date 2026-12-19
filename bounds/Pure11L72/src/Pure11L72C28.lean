import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t204775 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t204775_ok : checkTreeNode 11 72 13 [5,3,0,1,6,10,12,2,9,4] [] [] t204775 = true := by
  decide +kernel
def t204774 : CertTree := (.conflictDup 2 4 8 10)
theorem t204774_ok : checkTreeNode 11 72 13 [5,3,12,1,6,10,0,2,9,4] [] [] t204774 = true := by
  decide +kernel
def t204773 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204773_ok : checkTreeNode 11 72 13 [5,3,0,1,6,10,0,2,9,4] [12] [] t204773 = true := by
  decide +kernel
def t179583 : CertTree := (.branch false t204773 [(2,t204774),(6,t204775)])
theorem t179583_ok : checkTreeNode 11 72 12 [5,3,0,1,6,10,0,2,9,4] [] [] t179583 = true := by
  dsimp only [t179583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204773_ok,t204774_ok,t204775_ok]
  decide +kernel
def t145814 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t145814_ok : checkTreeNode 11 72 11 [5,3,0,1,0,6,10,2,7,4] [] [] t145814 = true := by
  decide +kernel
def t145813 : CertTree := (.conflictDup 3 5 8 10)
theorem t145813_ok : checkTreeNode 11 72 11 [5,3,0,1,10,6,0,2,7,4] [] [] t145813 = true := by
  decide +kernel
def t145812 : CertTree := (.conflictDup 2 4 8 10)
theorem t145812_ok : checkTreeNode 11 72 11 [5,3,10,1,0,6,0,2,7,4] [] [] t145812 = true := by
  decide +kernel
def t145811 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145811_ok : checkTreeNode 11 72 11 [5,3,0,1,0,6,0,2,7,4] [10] [] t145811 = true := by
  decide +kernel
def t145810 : CertTree := (.dual 10000 [(741,p 0x4c831441882c518828c2),(370,p 0x44731439882c518828c2)] [])
theorem t145810_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,10,2,9,4] [] [] t145810 = true := by
  decide +kernel
def t145809 : CertTree := (.advance 7 9 t179583)
theorem t145809_ok : checkTreeNode 11 72 11 [5,3,0,1,6,10,0,2,9,4] [] [] t145809 = true := by
  dsimp only [t145809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179583_ok]
  decide +kernel
def t145808 : CertTree := (.conflictDup 1 3 8 10)
theorem t145808_ok : checkTreeNode 11 72 11 [5,3,10,1,6,0,0,2,9,4] [] [] t145808 = true := by
  decide +kernel
def t145807 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145807_ok : checkTreeNode 11 72 11 [5,3,0,1,6,0,0,2,9,4] [10] [] t145807 = true := by
  decide +kernel
def t145806 : CertTree := (.dual 5 [(1,p 0x1a294824418818c2),(2,p 0x294a)] [])
theorem t145806_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,10,2,6,5] [] [] t145806 = true := by
  decide +kernel
def t145805 : CertTree := (.conflictDup 3 5 8 10)
theorem t145805_ok : checkTreeNode 11 72 11 [4,3,0,1,10,9,0,2,6,5] [] [] t145805 = true := by
  decide +kernel
def t145804 : CertTree := (.conflictDup 2 4 8 10)
theorem t145804_ok : checkTreeNode 11 72 11 [4,3,10,1,0,9,0,2,6,5] [] [] t145804 = true := by
  decide +kernel
def t145803 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145803_ok : checkTreeNode 11 72 11 [4,3,0,1,0,9,0,2,6,5] [10] [] t145803 = true := by
  decide +kernel
def t106743 : CertTree := (.branch false t145811 [(2,t145812),(4,t145813),(6,t145814)])
theorem t106743_ok : checkTreeNode 11 72 10 [5,3,0,1,0,6,0,2,7,4] [] [] t106743 = true := by
  dsimp only [t106743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145811_ok,t145812_ok,t145813_ok,t145814_ok]
  decide +kernel
def t106742 : CertTree := (.branch false t145807 [(2,t145808),(5,t145809),(6,t145810)])
theorem t106742_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,0,2,9,4] [] [] t106742 = true := by
  dsimp only [t106742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145807_ok,t145808_ok,t145809_ok,t145810_ok]
  decide +kernel
def t106741 : CertTree := (.dual 17 [(1,p 0x54a4a0524e44831441882c518828c2),(1,p 0x54a4a0524e44831439882c518820c2)] [])
theorem t106741_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,9,2,0,4] [] [] t106741 = true := by
  decide +kernel
def t106740 : CertTree := (.dual 10000 [(455,p 0x54a4a0a92730839441c834618830c2),(454,p 0x54a4a0a92730839441c834518828c2)] [])
theorem t106740_ok : checkTreeNode 11 72 10 [5,3,0,1,6,9,0,2,0,4] [] [] t106740 = true := by
  decide +kernel
def t106739 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t106739_ok : checkTreeNode 11 72 10 [5,3,9,1,6,0,0,2,0,4] [] [] t106739 = true := by
  decide +kernel
def t106738 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t106738_ok : checkTreeNode 11 72 10 [5,3,0,1,6,0,0,2,0,4] [9] [] t106738 = true := by
  decide +kernel
def t106737 : CertTree := (.conflictDup 6 8 8 10)
theorem t106737_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,9,2,6,5] [] [] t106737 = true := by
  decide +kernel
def t106736 : CertTree := (.branch false t145803 [(2,t145804),(4,t145805),(6,t145806)])
theorem t106736_ok : checkTreeNode 11 72 10 [4,3,0,1,0,9,0,2,6,5] [] [] t106736 = true := by
  dsimp only [t106736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145803_ok,t145804_ok,t145805_ok,t145806_ok]
  decide +kernel
def t106735 : CertTree := (.dual 2 [(1,p 0x44631820c6),(1,p 0x318c)] [])
theorem t106735_ok : checkTreeNode 11 72 10 [4,3,0,1,9,0,0,2,6,5] [] [] t106735 = true := by
  decide +kernel
def t106734 : CertTree := (.conflictDup 1 4 7 10)
theorem t106734_ok : checkTreeNode 11 72 10 [4,3,9,1,0,0,0,2,6,5] [] [] t106734 = true := by
  decide +kernel
def t106733 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t106733_ok : checkTreeNode 11 72 10 [4,3,0,1,0,0,0,2,6,5] [9] [] t106733 = true := by
  decide +kernel
def t106732 : CertTree := (.conflictDup 5 7 7 10)
theorem t106732_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,9,2,8,5] [] [] t106732 = true := by
  decide +kernel
def t106731 : CertTree := (.conflictDup 4 6 7 10)
theorem t106731_ok : checkTreeNode 11 72 10 [4,3,0,1,9,6,0,2,8,5] [] [] t106731 = true := by
  decide +kernel
def t106730 : CertTree := (.conflictDup 1 4 8 10)
theorem t106730_ok : checkTreeNode 11 72 10 [4,3,9,1,0,6,0,2,8,5] [] [] t106730 = true := by
  decide +kernel
def t106729 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106729_ok : checkTreeNode 11 72 10 [4,3,0,1,0,6,0,2,8,5] [9] [] t106729 = true := by
  decide +kernel
def t67431 : CertTree := (.conflictDup 0 2 6 8)
theorem t67431_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,8,2,7,5] [] [] t67431 = true := by
  decide +kernel
def t67430 : CertTree := (.conflictDup 3 6 8 10)
theorem t67430_ok : checkTreeNode 11 72 9 [4,6,0,1,8,3,0,2,7,5] [] [] t67430 = true := by
  decide +kernel
def t67429 : CertTree := (.conflictDup 1 3 7 10)
theorem t67429_ok : checkTreeNode 11 72 9 [4,6,8,1,0,3,0,2,7,5] [] [] t67429 = true := by
  decide +kernel
def t67428 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67428_ok : checkTreeNode 11 72 9 [4,6,0,1,0,3,0,2,7,5] [8] [] t67428 = true := by
  decide +kernel
def t67427 : CertTree := (.advance 7 9 t106743)
theorem t67427_ok : checkTreeNode 11 72 9 [5,3,0,1,0,6,0,2,7,4] [] [] t67427 = true := by
  dsimp only [t67427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106743_ok]
  decide +kernel
def t67426 : CertTree := (.branch false t106738 [(2,t106739),(5,t106740),(6,t106741),(8,t106742)])
theorem t67426_ok : checkTreeNode 11 72 9 [5,3,0,1,6,0,0,2,0,4] [] [] t67426 = true := by
  dsimp only [t67426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106738_ok,t106739_ok,t106740_ok,t106741_ok,t106742_ok]
  decide +kernel
def t67425 : CertTree := (.branch false t106733 [(2,t106734),(4,t106735),(5,t106736),(6,t106737)])
theorem t67425_ok : checkTreeNode 11 72 9 [4,3,0,1,0,0,0,2,6,5] [] [] t67425 = true := by
  dsimp only [t67425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106733_ok,t106734_ok,t106735_ok,t106736_ok,t106737_ok]
  decide +kernel
def t67424 : CertTree := (.branch false t106729 [(2,t106730),(4,t106731),(6,t106732)])
theorem t67424_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,0,2,8,5] [] [] t67424 = true := by
  dsimp only [t67424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106729_ok,t106730_ok,t106731_ok,t106732_ok]
  decide +kernel
def t67423 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67423_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,8,2,0,5] [] [] t67423 = true := by
  decide +kernel
def t67422 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67422_ok : checkTreeNode 11 72 9 [4,3,0,1,8,6,0,2,0,5] [] [] t67422 = true := by
  decide +kernel
def t67421 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67421_ok : checkTreeNode 11 72 9 [4,3,8,1,0,6,0,2,0,5] [] [] t67421 = true := by
  decide +kernel
def t67420 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67420_ok : checkTreeNode 11 72 9 [4,3,0,1,0,6,0,2,0,5] [8] [] t67420 = true := by
  decide +kernel
def t36008 : CertTree := (.conflictDup 5 7 8 10)
theorem t36008_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,7,2,6,4] [] [] t36008 = true := by
  decide +kernel
def t36007 : CertTree := (.conflictDup 4 6 8 10)
theorem t36007_ok : checkTreeNode 11 72 8 [5,0,0,1,7,3,0,2,6,4] [] [] t36007 = true := by
  decide +kernel
def t36006 : CertTree := (.conflictDup 2 4 7 9)
theorem t36006_ok : checkTreeNode 11 72 8 [5,0,7,1,0,3,0,2,6,4] [] [] t36006 = true := by
  decide +kernel
def t36005 : CertTree := (.conflictDup 0 2 7 10)
theorem t36005_ok : checkTreeNode 11 72 8 [5,7,0,1,0,3,0,2,6,4] [] [] t36005 = true := by
  decide +kernel
def t36004 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36004_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,0,2,6,4] [7] [] t36004 = true := by
  decide +kernel
def t36003 : CertTree := (.conflictDup 0 2 8 10)
theorem t36003_ok : checkTreeNode 11 72 8 [5,6,0,1,0,3,0,2,7,4] [] [] t36003 = true := by
  decide +kernel
def t36002 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t36002_ok : checkTreeNode 11 72 8 [5,6,0,1,0,3,7,2,0,4] [] [] t36002 = true := by
  decide +kernel
def t36001 : CertTree := (.conflictDup 0 2 3 6)
theorem t36001_ok : checkTreeNode 11 72 8 [5,6,0,1,7,3,0,2,0,4] [] [] t36001 = true := by
  decide +kernel
def t36000 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36000_ok : checkTreeNode 11 72 8 [5,6,7,1,0,3,0,2,0,4] [] [] t36000 = true := by
  decide +kernel
def t35999 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35999_ok : checkTreeNode 11 72 8 [5,6,0,1,0,3,0,2,0,4] [7] [] t35999 = true := by
  decide +kernel
def t35998 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t35998_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,7,2,6,5] [] [] t35998 = true := by
  decide +kernel
def t35997 : CertTree := (.conflictDup 3 6 8 10)
theorem t35997_ok : checkTreeNode 11 72 8 [4,0,0,1,7,3,0,2,6,5] [] [] t35997 = true := by
  decide +kernel
def t35996 : CertTree := (.conflictDup 2 4 7 9)
theorem t35996_ok : checkTreeNode 11 72 8 [4,0,7,1,0,3,0,2,6,5] [] [] t35996 = true := by
  decide +kernel
def t35995 : CertTree := (.conflictDup 0 2 8 10)
theorem t35995_ok : checkTreeNode 11 72 8 [4,7,0,1,0,3,0,2,6,5] [] [] t35995 = true := by
  decide +kernel
def t35994 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35994_ok : checkTreeNode 11 72 8 [4,0,0,1,0,3,0,2,6,5] [7] [] t35994 = true := by
  decide +kernel
def t35993 : CertTree := (.branch false t67428 [(2,t67429),(4,t67430),(6,t67431)])
theorem t35993_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,0,2,7,5] [] [] t35993 = true := by
  dsimp only [t35993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67428_ok,t67429_ok,t67430_ok,t67431_ok]
  decide +kernel
def t35992 : CertTree := (.conflictDup 0 2 5 7)
theorem t35992_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,7,2,0,5] [] [] t35992 = true := by
  decide +kernel
def t35991 : CertTree := (.conflictDup 0 2 4 6)
theorem t35991_ok : checkTreeNode 11 72 8 [4,6,0,1,7,3,0,2,0,5] [] [] t35991 = true := by
  decide +kernel
def t35990 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35990_ok : checkTreeNode 11 72 8 [4,6,7,1,0,3,0,2,0,5] [] [] t35990 = true := by
  decide +kernel
def t35989 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35989_ok : checkTreeNode 11 72 8 [4,6,0,1,0,3,0,2,0,5] [7] [] t35989 = true := by
  decide +kernel
def t35988 : CertTree := (.conflictDup 0 2 7 9)
theorem t35988_ok : checkTreeNode 11 72 8 [6,3,0,1,0,5,0,2,7,4] [] [] t35988 = true := by
  decide +kernel
def t35987 : CertTree := (.conflictDup 0 2 6 8)
theorem t35987_ok : checkTreeNode 11 72 8 [6,3,0,1,0,5,7,2,0,4] [] [] t35987 = true := by
  decide +kernel
def t35986 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t35986_ok : checkTreeNode 11 72 8 [6,3,0,1,7,5,0,2,0,4] [] [] t35986 = true := by
  decide +kernel
def t35985 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t35985_ok : checkTreeNode 11 72 8 [6,3,7,1,0,5,0,2,0,4] [] [] t35985 = true := by
  decide +kernel
def t35984 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35984_ok : checkTreeNode 11 72 8 [6,3,0,1,0,5,0,2,0,4] [7] [] t35984 = true := by
  decide +kernel
def t35983 : CertTree := (.advance 0 2 t67427)
theorem t35983_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,0,2,7,4] [] [] t35983 = true := by
  dsimp only [t35983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67427_ok]
  decide +kernel
def t35982 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35982_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,7,2,0,4] [] [] t35982 = true := by
  decide +kernel
def t35981 : CertTree := (.conflictDup 0 2 3 5)
theorem t35981_ok : checkTreeNode 11 72 8 [5,3,0,1,7,6,0,2,0,4] [] [] t35981 = true := by
  decide +kernel
def t35980 : CertTree := (.conflictDup 0 2 2 4)
theorem t35980_ok : checkTreeNode 11 72 8 [5,3,7,1,0,6,0,2,0,4] [] [] t35980 = true := by
  decide +kernel
def t35979 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35979_ok : checkTreeNode 11 72 8 [5,3,0,1,0,6,0,2,0,4] [7] [] t35979 = true := by
  decide +kernel
def t35978 : CertTree := (.advance 0 2 t67426)
theorem t35978_ok : checkTreeNode 11 72 8 [5,3,0,1,6,0,0,2,0,4] [] [] t35978 = true := by
  dsimp only [t35978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67426_ok]
  decide +kernel
def t35977 : CertTree := (.advance 7 9 t67425)
theorem t35977_ok : checkTreeNode 11 72 8 [4,3,0,1,0,0,0,2,6,5] [] [] t35977 = true := by
  dsimp only [t35977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67425_ok]
  decide +kernel
def t35976 : CertTree := (.branch false t67420 [(2,t67421),(4,t67422),(6,t67423),(8,t67424)])
theorem t35976_ok : checkTreeNode 11 72 8 [4,3,0,1,0,6,0,2,0,5] [] [] t35976 = true := by
  dsimp only [t35976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67420_ok,t67421_ok,t67422_ok,t67423_ok,t67424_ok]
  decide +kernel
def t16533 : CertTree := (.branch false t36004 [(1,t36005),(2,t36006),(4,t36007),(6,t36008)])
theorem t16533_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,0,2,6,4] [] [] t16533 = true := by
  dsimp only [t16533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36004_ok,t36005_ok,t36006_ok,t36007_ok,t36008_ok]
  decide +kernel
def t16532 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16532_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,6,2,0,4] [] [] t16532 = true := by
  decide +kernel
def t16531 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16531_ok : checkTreeNode 11 72 7 [5,0,0,1,6,3,0,2,0,4] [] [] t16531 = true := by
  decide +kernel
def t16530 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16530_ok : checkTreeNode 11 72 7 [5,0,6,1,0,3,0,2,0,4] [] [] t16530 = true := by
  decide +kernel
def t16529 : CertTree := (.branch false t35999 [(2,t36000),(4,t36001),(6,t36002),(8,t36003)])
theorem t16529_ok : checkTreeNode 11 72 7 [5,6,0,1,0,3,0,2,0,4] [] [] t16529 = true := by
  dsimp only [t16529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35999_ok,t36000_ok,t36001_ok,t36002_ok,t36003_ok]
  decide +kernel
def t16528 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16528_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,0,2,0,4] [6] [] t16528 = true := by
  decide +kernel
def t16527 : CertTree := (.branch false t35994 [(1,t35995),(2,t35996),(4,t35997),(6,t35998)])
theorem t16527_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,2,6,5] [] [] t16527 = true := by
  dsimp only [t16527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35994_ok,t35995_ok,t35996_ok,t35997_ok,t35998_ok]
  decide +kernel
def t16526 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16526_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,6,2,0,5] [] [] t16526 = true := by
  decide +kernel
def t16525 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16525_ok : checkTreeNode 11 72 7 [4,0,0,1,6,3,0,2,0,5] [] [] t16525 = true := by
  decide +kernel
def t16524 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16524_ok : checkTreeNode 11 72 7 [4,0,6,1,0,3,0,2,0,5] [] [] t16524 = true := by
  decide +kernel
def t16523 : CertTree := (.branch false t35989 [(2,t35990),(4,t35991),(6,t35992),(8,t35993)])
theorem t16523_ok : checkTreeNode 11 72 7 [4,6,0,1,0,3,0,2,0,5] [] [] t16523 = true := by
  dsimp only [t16523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35989_ok,t35990_ok,t35991_ok,t35992_ok,t35993_ok]
  decide +kernel
def t16522 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16522_ok : checkTreeNode 11 72 7 [4,0,0,1,0,3,0,2,0,5] [6] [] t16522 = true := by
  decide +kernel
def t16521 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(2,p 0x3)] [])
theorem t16521_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,0,2,6,4] [] [] t16521 = true := by
  decide +kernel
def t16520 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t16520_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,6,2,0,4] [] [] t16520 = true := by
  decide +kernel
def t16519 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16519_ok : checkTreeNode 11 72 7 [0,3,0,1,6,5,0,2,0,4] [] [] t16519 = true := by
  decide +kernel
def t16518 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16518_ok : checkTreeNode 11 72 7 [0,3,6,1,0,5,0,2,0,4] [] [] t16518 = true := by
  decide +kernel
def t16517 : CertTree := (.branch false t35984 [(2,t35985),(4,t35986),(6,t35987),(8,t35988)])
theorem t16517_ok : checkTreeNode 11 72 7 [6,3,0,1,0,5,0,2,0,4] [] [] t16517 = true := by
  dsimp only [t16517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35984_ok,t35985_ok,t35986_ok,t35987_ok,t35988_ok]
  decide +kernel
def t16516 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16516_ok : checkTreeNode 11 72 7 [0,3,0,1,0,5,0,2,0,4] [6] [] t16516 = true := by
  decide +kernel
def t16515 : CertTree := (.conflictDup 0 2 7 9)
theorem t16515_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,0,2,6,4] [] [] t16515 = true := by
  decide +kernel
def t16514 : CertTree := (.conflictDup 0 2 6 8)
theorem t16514_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,6,2,0,4] [] [] t16514 = true := by
  decide +kernel
def t16513 : CertTree := (.branch false t35979 [(2,t35980),(4,t35981),(6,t35982),(8,t35983)])
theorem t16513_ok : checkTreeNode 11 72 7 [5,3,0,1,0,6,0,2,0,4] [] [] t16513 = true := by
  dsimp only [t16513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35979_ok,t35980_ok,t35981_ok,t35982_ok,t35983_ok]
  decide +kernel
def t16512 : CertTree := (.advance 3 5 t35978)
theorem t16512_ok : checkTreeNode 11 72 7 [5,3,0,1,6,0,0,2,0,4] [] [] t16512 = true := by
  dsimp only [t16512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35978_ok]
  decide +kernel
def t16511 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t16511_ok : checkTreeNode 11 72 7 [5,3,6,1,0,0,0,2,0,4] [] [] t16511 = true := by
  decide +kernel
def t16510 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16510_ok : checkTreeNode 11 72 7 [5,3,0,1,0,0,0,2,0,4] [6] [] t16510 = true := by
  decide +kernel
def t16509 : CertTree := (.advance 0 2 t35977)
theorem t16509_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,0,2,6,5] [] [] t16509 = true := by
  dsimp only [t16509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35977_ok]
  decide +kernel
def t16508 : CertTree := (.dual 9999 [(465,p 0xa94940a49caa241482c518828c2),(233,p 0xa94940a49c89e31482c418820c2),(697,p 0xa94940a49c89a314824418820c2),(349,p 0x132528162948)] [])
theorem t16508_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,6,2,0,5] [] [] t16508 = true := by
  decide +kernel
def t16507 : CertTree := (.advance 0 2 t35976)
theorem t16507_ok : checkTreeNode 11 72 7 [4,3,0,1,0,6,0,2,0,5] [] [] t16507 = true := by
  dsimp only [t16507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35976_ok]
  decide +kernel
def t16506 : CertTree := (.conflictDup 0 2 3 5)
theorem t16506_ok : checkTreeNode 11 72 7 [4,3,0,1,6,0,0,2,0,5] [] [] t16506 = true := by
  decide +kernel
def t16505 : CertTree := (.conflictDup 0 2 2 4)
theorem t16505_ok : checkTreeNode 11 72 7 [4,3,6,1,0,0,0,2,0,5] [] [] t16505 = true := by
  decide +kernel
def t16504 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16504_ok : checkTreeNode 11 72 7 [4,3,0,1,0,0,0,2,0,5] [6] [] t16504 = true := by
  decide +kernel
def t5796 : CertTree := (.dual 4 [(1,p 0x44839868c5209245)] [])
theorem t5796_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,2,5,4] [] [] t5796 = true := by
  decide +kernel
def t5795 : CertTree := (.dual 30 [(1,p 0x15292814938a49888e520d2cb),(2,p 0xa94940a49c78c520b249),(2,p 0x54a4a068a52071c7),(1,p 0xa4a4294a145),(9,p 0x3)] [])
theorem t5795_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,5,2,0,4] [] [] t5795 = true := by
  decide +kernel
def t5794 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e50e720d34d),(555,p 0xa94940f1ce60e72871c7),(556,p 0x54a4a078e73071c7),(3333,p 0x3)] [])
theorem t5794_ok : checkTreeNode 11 72 6 [0,0,0,1,5,3,0,2,0,4] [] [] t5794 = true := by
  decide +kernel
def t5793 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5793_ok : checkTreeNode 11 72 6 [0,0,5,1,0,3,0,2,0,4] [] [] t5793 = true := by
  decide +kernel
def t5792 : CertTree := (.dual 50 [(3,p 0x1529282a51cc44829068c3109),(1,p 0x1529282641cc3462906883109),(1,p 0x1529282641cc3462904883109),(1,p 0x1529282241cc3462904883109),(12,p 0x129483)] [])
theorem t5792_ok : checkTreeNode 11 72 6 [0,5,0,1,0,3,0,2,0,4] [] [] t5792 = true := by
  decide +kernel
def t5791 : CertTree := (.branch false t16528 [(1,t16529),(2,t16530),(4,t16531),(6,t16532),(8,t16533)])
theorem t5791_ok : checkTreeNode 11 72 6 [5,0,0,1,0,3,0,2,0,4] [] [] t5791 = true := by
  dsimp only [t5791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16528_ok,t16529_ok,t16530_ok,t16531_ok,t16532_ok,t16533_ok]
  decide +kernel
def t5790 : CertTree := (.dual 30 [(1,p 0x2a525054a39888e520d2cb),(2,p 0x2a525054839878c520b249),(2,p 0x2a52503c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t5790_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,2,0,4] [5] [] t5790 = true := by
  decide +kernel
def t5789 : CertTree := (.branch false t16522 [(1,t16523),(2,t16524),(4,t16525),(6,t16526),(8,t16527)])
theorem t5789_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,2,0,5] [] [] t5789 = true := by
  dsimp only [t5789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16522_ok,t16523_ok,t16524_ok,t16525_ok,t16526_ok,t16527_ok]
  decide +kernel
def t5788 : CertTree := (.dual 10001 [(294,p 0x2a529229482a51cc4c929069a2882),(882,p 0x2a529229482649cc3462905922082),(295,p 0xa94a48a52041ce34629048a1082),(1470,p 0xa5281084),(3530,p 0x5294)] [])
theorem t5788_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,2,5,0] [] [] t5788 = true := by
  decide +kernel
def t5787 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c4472906962882),(2,p 0x1554a4a0524e3c62905922082),(2,p 0xaaa525034529038e1882),(1,p 0x2a525214a50a1082),(9,p 0x5294)] [])
theorem t5787_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,5,2,0,0] [] [] t5787 = true := by
  decide +kernel
def t5786 : CertTree := (.dual 9998 [(816,p 0x2aa94941524e61072883906962882),(102,p 0x2aa94941520e60e72873905962882),(102,p 0x2aa94940839c5962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5786_ok : checkTreeNode 11 72 6 [4,0,0,1,5,3,0,2,0,0] [] [] t5786 = true := by
  decide +kernel
def t5785 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5785_ok : checkTreeNode 11 72 6 [4,0,5,1,0,3,0,2,0,0] [] [] t5785 = true := by
  decide +kernel
def t5784 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(588,p 0x2aa94941320e61a314824418820c2),(2353,p 0x2a4a52)] [])
theorem t5784_ok : checkTreeNode 11 72 6 [4,5,0,1,0,3,0,2,0,0] [] [] t5784 = true := by
  decide +kernel
def t5783 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t5783_ok : checkTreeNode 11 72 6 [4,0,0,1,0,3,0,2,0,0] [5] [] t5783 = true := by
  decide +kernel
def t5782 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t5782_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,2,5,4] [] [] t5782 = true := by
  decide +kernel
def t5781 : CertTree := (.dual 100 [(2,p 0x15292814939544829058a3109),(9,p 0x1529281493933c729058a3109),(3,p 0x15292814938f2c52904883105),(1,p 0x5494a058a5205)] [])
theorem t5781_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,5,2,0,4] [] [] t5781 = true := by
  decide +kernel
def t5780 : CertTree := (.branch false t16516 [(0,t16517),(2,t16518),(4,t16519),(6,t16520),(8,t16521)])
theorem t5780_ok : checkTreeNode 11 72 6 [0,3,0,1,0,5,0,2,0,4] [] [] t5780 = true := by
  dsimp only [t5780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16516_ok,t16517_ok,t16518_ok,t16519_ok,t16520_ok,t16521_ok]
  decide +kernel
def t5779 : CertTree := (.dual 20 [(1,p 0x1529282aa90628831068c310b),(1,p 0x1529282a88e628731058a310b),(6,p 0x129483),(4,p 0x3)] [])
theorem t5779_ok : checkTreeNode 11 72 6 [0,3,0,1,5,0,0,2,0,4] [] [] t5779 = true := by
  decide +kernel
def t5778 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5778_ok : checkTreeNode 11 72 6 [0,3,5,1,0,0,0,2,0,4] [] [] t5778 = true := by
  decide +kernel
def t5777 : CertTree := (.branch false t16510 [(2,t16511),(4,t16512),(5,t16513),(6,t16514),(8,t16515)])
theorem t5777_ok : checkTreeNode 11 72 6 [5,3,0,1,0,0,0,2,0,4] [] [] t5777 = true := by
  dsimp only [t5777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16510_ok,t16511_ok,t16512_ok,t16513_ok,t16514_ok,t16515_ok]
  decide +kernel
def t5776 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5776_ok : checkTreeNode 11 72 6 [0,3,0,1,0,0,0,2,0,4] [5] [] t5776 = true := by
  decide +kernel
def t5775 : CertTree := (.branch false t16504 [(2,t16505),(4,t16506),(5,t16507),(6,t16508),(8,t16509)])
theorem t5775_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,2,0,5] [] [] t5775 = true := by
  dsimp only [t5775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16504_ok,t16505_ok,t16506_ok,t16507_ok,t16508_ok,t16509_ok]
  decide +kernel
def t5774 : CertTree := (.conflictDup 0 2 7 9)
theorem t5774_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,2,5,0] [] [] t5774 = true := by
  decide +kernel
def t5773 : CertTree := (.conflictDup 0 2 6 8)
theorem t5773_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,5,2,0,0] [] [] t5773 = true := by
  decide +kernel
def t5772 : CertTree := (.dual 9997 [(588,p 0x2aa94941528e622414834618828c2),(588,p 0x2aa94941320e61a314824418820c2),(2353,p 0x2a4a52)] [])
theorem t5772_ok : checkTreeNode 11 72 6 [4,3,0,1,0,5,0,2,0,0] [] [] t5772 = true := by
  decide +kernel
def t5771 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418834518828c2),(102,p 0x2aa94941544731439882c518828c2),(102,p 0x2aa94941134631431882c518828c2),(3266,p 0x2a4a52)] [])
theorem t5771_ok : checkTreeNode 11 72 6 [4,3,0,1,5,0,0,2,0,0] [] [] t5771 = true := by
  decide +kernel
def t5770 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t5770_ok : checkTreeNode 11 72 6 [4,3,5,1,0,0,0,2,0,0] [] [] t5770 = true := by
  decide +kernel
def t5769 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t5769_ok : checkTreeNode 11 72 6 [4,3,0,1,0,0,0,2,0,0] [5] [] t5769 = true := by
  decide +kernel
def t1585 : CertTree := (.branch false t5790 [(0,t5791),(1,t5792),(2,t5793),(4,t5794),(6,t5795),(8,t5796)])
theorem t1585_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,2,0,4] [] [] t1585 = true := by
  dsimp only [t1585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5790_ok,t5791_ok,t5792_ok,t5793_ok,t5794_ok,t5795_ok,t5796_ok]
  decide +kernel
def t1584 : CertTree := (.dual 9999 [(714,p 0x54a524529054a39888e520d2cb),(119,p 0x54a524529054a39868c520d249),(238,p 0x54a52452904c839868c520d249),(2143,p 0x2a5292143),(834,p 0x14a503)] [])
theorem t1584_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,2,4,0] [] [] t1584 = true := by
  decide +kernel
def t1583 : CertTree := (.dual 30 [(1,p 0x555292814938a49888e520d2cb),(2,p 0x2aa94940a49c78c520b249),(2,p 0x1554a4a068a52071c7),(1,p 0x54a4a4294a145),(9,p 0x14a503)] [])
theorem t1583_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,4,2,0,0] [] [] t1583 = true := by
  decide +kernel
def t1582 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e50e720d2cb),(2,p 0x2aa94941520e60e728b249),(2,p 0x1554a4a078e73071c7),(1,p 0x54a4a439ce145),(9,p 0x14a503)] [])
theorem t1582_ok : checkTreeNode 11 72 5 [0,0,0,1,4,3,0,2,0,0] [] [] t1582 = true := by
  decide +kernel
def t1581 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44729031462cb),(2,p 0x55529282a41cc3c62902946249),(2,p 0x2aa94940f1ce61a29481c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t1581_ok : checkTreeNode 11 72 5 [0,0,4,1,0,3,0,2,0,0] [] [] t1581 = true := by
  decide +kernel
def t1580 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1580_ok : checkTreeNode 11 72 5 [0,4,0,1,0,3,0,2,0,0] [] [] t1580 = true := by
  decide +kernel
def t1579 : CertTree := (.branch false t5783 [(1,t5784),(2,t5785),(4,t5786),(6,t5787),(8,t5788),(9,t5789)])
theorem t1579_ok : checkTreeNode 11 72 5 [4,0,0,1,0,3,0,2,0,0] [] [] t1579 = true := by
  dsimp only [t1579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5783_ok,t5784_ok,t5785_ok,t5786_ok,t5787_ok,t5788_ok,t5789_ok]
  decide +kernel
def t1578 : CertTree := (.dual 30 [(1,p 0xaaa525054a39888e520d2cb),(2,p 0xaaa525054839878c520b249),(2,p 0xaaa52503c739868a52071c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t1578_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,2,0,0] [4] [] t1578 = true := by
  decide +kernel
def t1577 : CertTree := (.branch false t5776 [(0,t5777),(2,t5778),(4,t5779),(5,t5780),(6,t5781),(8,t5782)])
theorem t1577_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,2,0,4] [] [] t1577 = true := by
  dsimp only [t1577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5776_ok,t5777_ok,t5778_ok,t5779_ok,t5780_ok,t5781_ok,t5782_ok]
  decide +kernel
def t1576 : CertTree := (.dual 10002 [(1667,p 0x54a52452904d13462904883109),(833,p 0xa94a48a52089a58a5205),(833,p 0x1529491a58a5205)] [])
theorem t1576_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,2,4,0] [] [] t1576 = true := by
  decide +kernel
def t1575 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t1575_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,4,2,0,0] [] [] t1575 = true := by
  decide +kernel
def t1574 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1574_ok : checkTreeNode 11 72 5 [0,3,0,1,0,4,0,2,0,0] [] [] t1574 = true := by
  decide +kernel
def t1573 : CertTree := (.dual 10003 [(667,p 0x55529282a990628831068c310b),(666,p 0x55529282268c62863104883105),(1334,p 0x55325280e7385),(2666,p 0x14a503)] [])
theorem t1573_ok : checkTreeNode 11 72 5 [0,3,0,1,4,0,0,2,0,0] [] [] t1573 = true := by
  decide +kernel
def t1572 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394818a30a510b),(2,p 0x2aa94941544f18a40a5189),(2,p 0x1554a4a079e68a5207),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t1572_ok : checkTreeNode 11 72 5 [0,3,4,1,0,0,0,2,0,0] [] [] t1572 = true := by
  decide +kernel
def t1571 : CertTree := (.branch false t5769 [(2,t5770),(4,t5771),(5,t5772),(6,t5773),(8,t5774),(9,t5775)])
theorem t1571_ok : checkTreeNode 11 72 5 [4,3,0,1,0,0,0,2,0,0] [] [] t1571 = true := by
  dsimp only [t1571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5769_ok,t5770_ok,t5771_ok,t5772_ok,t5773_ok,t5774_ok,t5775_ok]
  decide +kernel
def t1570 : CertTree := (.dual 30 [(1,p 0xaaa525055544729068a310b),(2,p 0xaaa52505513c62905883109),(2,p 0xaaa52503cf3452903863107),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t1570_ok : checkTreeNode 11 72 5 [0,3,0,1,0,0,0,2,0,0] [4] [] t1570 = true := by
  decide +kernel
def t300 : CertTree := (.dual 10004 [(78,p 0xa94a48a520aaa992520d34b),(310,p 0xa94a48a520aa678c520b249),(620,p 0xa94a48a520aa668c520b249),(310,p 0xa94a48a520aa268c520b249),(232,p 0xa94a48a52079a68c5209145),(698,p 0xa94a48a5206962948145),(1861,p 0x14a503)] [])
theorem t300_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,2,3,0] [] [] t300 = true := by
  decide +kernel
def t299 : CertTree := (.dual 10001 [(263,p 0xaaa525029272a88e520d2cb),(1053,p 0xaaa525029272278c520b249),(789,p 0x1529291a294a145),(2895,p 0x14a503)] [])
theorem t299_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,3,2,0,0] [] [] t299 = true := by
  decide +kernel
def t298 : CertTree := (.branch false t1578 [(0,t1579),(1,t1580),(2,t1581),(4,t1582),(6,t1583),(8,t1584),(9,t1585)])
theorem t298_ok : checkTreeNode 11 72 4 [0,0,0,1,0,3,0,2,0,0] [] [] t298 = true := by
  dsimp only [t298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1578_ok,t1579_ok,t1580_ok,t1581_ok,t1582_ok,t1583_ok,t1584_ok,t1585_ok]
  decide +kernel
def t297 : CertTree := (.dual 50 [(2,p 0xaaa525055524c512620d34b),(1,p 0xaaa52505511cc50e620d2cb),(2,p 0xaaa525054f1cc50e620b2cb),(3,p 0x2a5252143),(5,p 0x2a4a52143),(17,p 0x14a503)] [])
theorem t297_ok : checkTreeNode 11 72 4 [0,0,0,1,3,0,0,2,0,0] [] [] t297 = true := by
  decide +kernel
def t296 : CertTree := (.dual 10003 [(53,p 0xaaa52505533c7290394634d),(263,p 0xaaa52505513c62903146249),(947,p 0xaaa52505513c62902946249),(53,p 0xaaa52504d13c62902946249),(263,p 0xaaa52503cf3462902946249),(158,p 0x54a4a479a294a145),(316,p 0x1525290c6303),(2947,p 0x14a503)] [])
theorem t296_ok : checkTreeNode 11 72 4 [0,0,3,1,0,0,0,2,0,0] [] [] t296 = true := by
  decide +kernel
def t295 : CertTree := (.branch false t1570 [(0,t1571),(2,t1572),(4,t1573),(5,t1574),(6,t1575),(8,t1576),(9,t1577)])
theorem t295_ok : checkTreeNode 11 72 4 [0,3,0,1,0,0,0,2,0,0] [] [] t295 = true := by
  dsimp only [t295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1570_ok,t1571_ok,t1572_ok,t1573_ok,t1574_ok,t1575_ok,t1576_ok,t1577_ok]
  decide +kernel
end Pure11L72
