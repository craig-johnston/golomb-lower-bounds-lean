import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210631 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t210631_ok : checkTreeNode 11 72 14 [1,5,4,0,8,3,13,2,12,7] [] [] t210631 = true := by
  decide +kernel
def t210630 : CertTree := (.conflictDup 3 5 7 10)
theorem t210630_ok : checkTreeNode 11 72 14 [1,5,4,13,8,3,0,2,12,7] [] [] t210630 = true := by
  decide +kernel
def t210629 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t210629_ok : checkTreeNode 11 72 14 [1,5,4,0,8,3,0,2,12,7] [13] [] t210629 = true := by
  decide +kernel
def t189254 : CertTree := (.conflictDup 0 3 6 9)
theorem t189254_ok : checkTreeNode 11 72 13 [1,8,10,4,0,3,12,2,5,6] [] [] t189254 = true := by
  decide +kernel
def t189253 : CertTree := (.conflictDup 0 3 3 6)
theorem t189253_ok : checkTreeNode 11 72 13 [1,8,10,4,12,3,0,2,5,6] [] [] t189253 = true := by
  decide +kernel
def t189252 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t189252_ok : checkTreeNode 11 72 13 [1,8,10,4,0,3,0,2,5,6] [12] [] t189252 = true := by
  decide +kernel
def t189251 : CertTree := (.branch false t210629 [(3,t210630),(6,t210631)])
theorem t189251_ok : checkTreeNode 11 72 13 [1,5,4,0,8,3,0,2,12,7] [] [] t189251 = true := by
  dsimp only [t189251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210629_ok,t210630_ok,t210631_ok]
  decide +kernel
def t189250 : CertTree := (.dual 9999 [(833,p 0x15292812938949868c41842082102),(1667,p 0x152528122106)] [])
theorem t189250_ok : checkTreeNode 11 72 13 [1,5,4,0,8,3,12,2,0,7] [] [] t189250 = true := by
  decide +kernel
def t189249 : CertTree := (.dual 6 [(1,p 0x2a525044839841ca)] [])
theorem t189249_ok : checkTreeNode 11 72 13 [1,5,4,12,8,3,0,2,0,7] [] [] t189249 = true := by
  decide +kernel
def t189248 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t189248_ok : checkTreeNode 11 72 13 [1,5,4,0,8,3,0,2,0,7] [12] [] t189248 = true := by
  decide +kernel
def t159056 : CertTree := (.branch false t189252 [(4,t189253),(6,t189254)])
theorem t159056_ok : checkTreeNode 11 72 12 [1,8,10,4,0,3,0,2,5,6] [] [] t159056 = true := by
  dsimp only [t159056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189252_ok,t189253_ok,t189254_ok]
  decide +kernel
def t159055 : CertTree := (.conflictDup 3 5 6 8)
theorem t159055_ok : checkTreeNode 11 72 12 [1,5,0,4,9,3,11,2,8,7] [] [] t159055 = true := by
  decide +kernel
def t159054 : CertTree := (.conflictDup 2 4 8 10)
theorem t159054_ok : checkTreeNode 11 72 12 [1,5,11,4,9,3,0,2,8,7] [] [] t159054 = true := by
  decide +kernel
def t159053 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t159053_ok : checkTreeNode 11 72 12 [1,5,0,4,9,3,0,2,8,7] [11] [] t159053 = true := by
  decide +kernel
def t159052 : CertTree := (.branch false t189248 [(3,t189249),(6,t189250),(8,t189251)])
theorem t159052_ok : checkTreeNode 11 72 12 [1,5,4,0,8,3,0,2,0,7] [] [] t159052 = true := by
  dsimp only [t159052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189248_ok,t189249_ok,t189250_ok,t189251_ok]
  decide +kernel
def t122493 : CertTree := (.conflictDup 5 7 7 10)
theorem t122493_ok : checkTreeNode 11 72 11 [1,8,0,4,0,3,10,2,5,6] [] [] t122493 = true := by
  decide +kernel
def t122492 : CertTree := (.conflictDup 4 6 7 10)
theorem t122492_ok : checkTreeNode 11 72 11 [1,8,0,4,10,3,0,2,5,6] [] [] t122492 = true := by
  decide +kernel
def t122491 : CertTree := (.advance 8 10 t159056)
theorem t122491_ok : checkTreeNode 11 72 11 [1,8,10,4,0,3,0,2,5,6] [] [] t122491 = true := by
  dsimp only [t122491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159056_ok]
  decide +kernel
def t122490 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122490_ok : checkTreeNode 11 72 11 [1,8,0,4,0,3,0,2,5,6] [10] [] t122490 = true := by
  decide +kernel
def t122489 : CertTree := (.branch false t159053 [(2,t159054),(6,t159055)])
theorem t122489_ok : checkTreeNode 11 72 11 [1,5,0,4,9,3,0,2,8,7] [] [] t122489 = true := by
  dsimp only [t122489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159053_ok,t159054_ok,t159055_ok]
  decide +kernel
def t122488 : CertTree := (.conflictDup 5 8 8 10)
theorem t122488_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,10,2,7,8] [] [] t122488 = true := by
  decide +kernel
def t122487 : CertTree := (.conflictDup 3 6 7 10)
theorem t122487_ok : checkTreeNode 11 72 11 [1,5,0,4,10,3,0,2,7,8] [] [] t122487 = true := by
  decide +kernel
def t122486 : CertTree := (.conflictDup 1 3 8 10)
theorem t122486_ok : checkTreeNode 11 72 11 [1,5,10,4,0,3,0,2,7,8] [] [] t122486 = true := by
  decide +kernel
def t122485 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122485_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,2,7,8] [10] [] t122485 = true := by
  decide +kernel
def t122484 : CertTree := (.conflictDup 0 3 7 9)
theorem t122484_ok : checkTreeNode 11 72 11 [1,7,4,0,6,3,0,2,10,5] [] [] t122484 = true := by
  decide +kernel
def t122483 : CertTree := (.conflictDup 0 3 6 8)
theorem t122483_ok : checkTreeNode 11 72 11 [1,7,4,0,6,3,10,2,0,5] [] [] t122483 = true := by
  decide +kernel
def t122482 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t122482_ok : checkTreeNode 11 72 11 [1,7,4,10,6,3,0,2,0,5] [] [] t122482 = true := by
  decide +kernel
def t122481 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t122481_ok : checkTreeNode 11 72 11 [1,7,4,0,6,3,0,2,0,5] [10] [] t122481 = true := by
  decide +kernel
def t122480 : CertTree := (.conflictDup 5 7 8 10)
theorem t122480_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,10,2,5,8] [] [] t122480 = true := by
  decide +kernel
def t122479 : CertTree := (.dual 10002 [(294,p 0xa94730939441c81ce31a3082),(1177,p 0x1320e6122082)] [])
theorem t122479_ok : checkTreeNode 11 72 11 [1,0,4,10,6,3,0,2,5,8] [] [] t122479 = true := by
  decide +kernel
def t122478 : CertTree := (.conflictDup 0 3 7 10)
theorem t122478_ok : checkTreeNode 11 72 11 [1,10,4,0,6,3,0,2,5,8] [] [] t122478 = true := by
  decide +kernel
def t122477 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122477_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,0,2,5,8] [10] [] t122477 = true := by
  decide +kernel
def t122476 : CertTree := (.conflictDup 5 7 8 10)
theorem t122476_ok : checkTreeNode 11 72 11 [1,0,4,0,5,3,10,2,7,6] [] [] t122476 = true := by
  decide +kernel
def t122475 : CertTree := (.conflictDup 3 5 7 10)
theorem t122475_ok : checkTreeNode 11 72 11 [1,0,4,10,5,3,0,2,7,6] [] [] t122475 = true := by
  decide +kernel
def t122474 : CertTree := (.conflictDup 0 3 7 10)
theorem t122474_ok : checkTreeNode 11 72 11 [1,10,4,0,5,3,0,2,7,6] [] [] t122474 = true := by
  decide +kernel
def t122473 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t122473_ok : checkTreeNode 11 72 11 [1,0,4,0,5,3,0,2,7,6] [10] [] t122473 = true := by
  decide +kernel
def t122472 : CertTree := (.advance 4 6 t159052)
theorem t122472_ok : checkTreeNode 11 72 11 [1,5,4,0,8,3,0,2,0,7] [] [] t122472 = true := by
  dsimp only [t122472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159052_ok]
  decide +kernel
def t83830 : CertTree := (.dual 10001 [(526,p 0x2239482c418820c2),(527,p 0x22394824418820c2),(526,p 0x1e294824418820c2)] [])
theorem t83830_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,9,2,8,5] [] [] t83830 = true := by
  decide +kernel
def t83829 : CertTree := (.conflictDup 3 5 8 10)
theorem t83829_ok : checkTreeNode 11 72 10 [1,6,0,4,9,3,0,2,8,5] [] [] t83829 = true := by
  decide +kernel
def t83828 : CertTree := (.conflictDup 2 4 8 10)
theorem t83828_ok : checkTreeNode 11 72 10 [1,6,9,4,0,3,0,2,8,5] [] [] t83828 = true := by
  decide +kernel
def t83827 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83827_ok : checkTreeNode 11 72 10 [1,6,0,4,0,3,0,2,8,5] [9] [] t83827 = true := by
  decide +kernel
def t83826 : CertTree := (.conflictDup 4 6 7 9)
theorem t83826_ok : checkTreeNode 11 72 10 [1,6,0,4,8,3,0,2,9,5] [] [] t83826 = true := by
  decide +kernel
def t83825 : CertTree := (.conflictDup 4 6 6 8)
theorem t83825_ok : checkTreeNode 11 72 10 [1,6,0,4,8,3,9,2,0,5] [] [] t83825 = true := by
  decide +kernel
def t83824 : CertTree := (.conflictDup 1 3 3 6)
theorem t83824_ok : checkTreeNode 11 72 10 [1,6,9,4,8,3,0,2,0,5] [] [] t83824 = true := by
  decide +kernel
def t83823 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t83823_ok : checkTreeNode 11 72 10 [1,6,0,4,8,3,0,2,0,5] [9] [] t83823 = true := by
  decide +kernel
def t83822 : CertTree := (.conflictDup 6 8 8 10)
theorem t83822_ok : checkTreeNode 11 72 10 [1,0,8,4,0,3,9,2,5,6] [] [] t83822 = true := by
  decide +kernel
def t83821 : CertTree := (.conflictDup 3 5 7 10)
theorem t83821_ok : checkTreeNode 11 72 10 [1,0,8,4,9,3,0,2,5,6] [] [] t83821 = true := by
  decide +kernel
def t83820 : CertTree := (.dual 5 [(1,p 0x2641cc3462902946)] [])
theorem t83820_ok : checkTreeNode 11 72 10 [1,9,8,4,0,3,0,2,5,6] [] [] t83820 = true := by
  decide +kernel
def t83819 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t83819_ok : checkTreeNode 11 72 10 [1,0,8,4,0,3,0,2,5,6] [9] [] t83819 = true := by
  decide +kernel
def t83818 : CertTree := (.branch false t122490 [(2,t122491),(4,t122492),(6,t122493)])
theorem t83818_ok : checkTreeNode 11 72 10 [1,8,0,4,0,3,0,2,5,6] [] [] t83818 = true := by
  dsimp only [t83818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122490_ok,t122491_ok,t122492_ok,t122493_ok]
  decide +kernel
def t83817 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t83817_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,9,2,8,7] [] [] t83817 = true := by
  decide +kernel
def t83816 : CertTree := (.advance 7 9 t122489)
theorem t83816_ok : checkTreeNode 11 72 10 [1,5,0,4,9,3,0,2,8,7] [] [] t83816 = true := by
  dsimp only [t83816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122489_ok]
  decide +kernel
def t83815 : CertTree := (.conflictDup 0 3 8 10)
theorem t83815_ok : checkTreeNode 11 72 10 [1,5,9,4,0,3,0,2,8,7] [] [] t83815 = true := by
  decide +kernel
def t83814 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83814_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,2,8,7] [9] [] t83814 = true := by
  decide +kernel
def t83813 : CertTree := (.branch false t122485 [(2,t122486),(4,t122487),(6,t122488)])
theorem t83813_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,2,7,8] [] [] t83813 = true := by
  dsimp only [t83813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122485_ok,t122486_ok,t122487_ok,t122488_ok]
  decide +kernel
def t83812 : CertTree := (.conflictDup 6 8 8 10)
theorem t83812_ok : checkTreeNode 11 72 10 [1,0,4,0,7,3,9,2,6,5] [] [] t83812 = true := by
  decide +kernel
def t83811 : CertTree := (.conflictDup 2 4 7 10)
theorem t83811_ok : checkTreeNode 11 72 10 [1,0,4,9,7,3,0,2,6,5] [] [] t83811 = true := by
  decide +kernel
def t83810 : CertTree := (.conflictDup 1 3 7 10)
theorem t83810_ok : checkTreeNode 11 72 10 [1,9,4,0,7,3,0,2,6,5] [] [] t83810 = true := by
  decide +kernel
def t83809 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t83809_ok : checkTreeNode 11 72 10 [1,0,4,0,7,3,0,2,6,5] [9] [] t83809 = true := by
  decide +kernel
def t83808 : CertTree := (.branch false t122481 [(3,t122482),(6,t122483),(8,t122484)])
theorem t83808_ok : checkTreeNode 11 72 10 [1,7,4,0,6,3,0,2,0,5] [] [] t83808 = true := by
  dsimp only [t83808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122481_ok,t122482_ok,t122483_ok,t122484_ok]
  decide +kernel
def t83807 : CertTree := (.conflictDup 6 8 8 10)
theorem t83807_ok : checkTreeNode 11 72 10 [1,0,4,8,0,3,9,2,5,6] [] [] t83807 = true := by
  decide +kernel
def t83806 : CertTree := (.conflictDup 2 4 4 6)
theorem t83806_ok : checkTreeNode 11 72 10 [1,0,4,8,9,3,0,2,5,6] [] [] t83806 = true := by
  decide +kernel
def t83805 : CertTree := (.conflictDup 1 3 7 10)
theorem t83805_ok : checkTreeNode 11 72 10 [1,9,4,8,0,3,0,2,5,6] [] [] t83805 = true := by
  decide +kernel
def t83804 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t83804_ok : checkTreeNode 11 72 10 [1,0,4,8,0,3,0,2,5,6] [9] [] t83804 = true := by
  decide +kernel
def t83803 : CertTree := (.branch false t122477 [(1,t122478),(3,t122479),(6,t122480)])
theorem t83803_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,0,2,5,8] [] [] t83803 = true := by
  dsimp only [t83803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122477_ok,t122478_ok,t122479_ok,t122480_ok]
  decide +kernel
def t83802 : CertTree := (.branch false t122473 [(1,t122474),(3,t122475),(6,t122476)])
theorem t83802_ok : checkTreeNode 11 72 10 [1,0,4,0,5,3,0,2,7,6] [] [] t83802 = true := by
  dsimp only [t83802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122473_ok,t122474_ok,t122475_ok,t122476_ok]
  decide +kernel
def t83801 : CertTree := (.advance 0 3 t122472)
theorem t83801_ok : checkTreeNode 11 72 10 [1,5,4,0,8,3,0,2,0,7] [] [] t83801 = true := by
  dsimp only [t83801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122472_ok]
  decide +kernel
def t49785 : CertTree := (.branch false t83827 [(2,t83828),(4,t83829),(6,t83830)])
theorem t49785_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,0,2,8,5] [] [] t49785 = true := by
  dsimp only [t49785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83827_ok,t83828_ok,t83829_ok,t83830_ok]
  decide +kernel
def t49784 : CertTree := (.dual 13 [(1,p 0x54a4a0524e29262241482c418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t49784_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,8,2,0,5] [] [] t49784 = true := by
  decide +kernel
def t49783 : CertTree := (.branch false t83823 [(2,t83824),(6,t83825),(8,t83826)])
theorem t49783_ok : checkTreeNode 11 72 9 [1,6,0,4,8,3,0,2,0,5] [] [] t49783 = true := by
  dsimp only [t49783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83823_ok,t83824_ok,t83825_ok,t83826_ok]
  decide +kernel
def t49782 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49782_ok : checkTreeNode 11 72 9 [1,6,8,4,0,3,0,2,0,5] [] [] t49782 = true := by
  decide +kernel
def t49781 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49781_ok : checkTreeNode 11 72 9 [1,6,0,4,0,3,0,2,0,5] [8] [] t49781 = true := by
  decide +kernel
def t49780 : CertTree := (.conflictDup 5 7 8 10)
theorem t49780_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,8,2,5,6] [] [] t49780 = true := by
  decide +kernel
def t49779 : CertTree := (.conflictDup 4 6 8 10)
theorem t49779_ok : checkTreeNode 11 72 9 [1,0,0,4,8,3,0,2,5,6] [] [] t49779 = true := by
  decide +kernel
def t49778 : CertTree := (.branch false t83819 [(1,t83820),(4,t83821),(6,t83822)])
theorem t49778_ok : checkTreeNode 11 72 9 [1,0,8,4,0,3,0,2,5,6] [] [] t49778 = true := by
  dsimp only [t49778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83819_ok,t83820_ok,t83821_ok,t83822_ok]
  decide +kernel
def t49777 : CertTree := (.advance 0 2 t83818)
theorem t49777_ok : checkTreeNode 11 72 9 [1,8,0,4,0,3,0,2,5,6] [] [] t49777 = true := by
  dsimp only [t49777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83818_ok]
  decide +kernel
def t49776 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49776_ok : checkTreeNode 11 72 9 [1,0,0,4,0,3,0,2,5,6] [8] [] t49776 = true := by
  decide +kernel
def t49775 : CertTree := (.branch false t83814 [(2,t83815),(4,t83816),(6,t83817)])
theorem t49775_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,2,8,7] [] [] t49775 = true := by
  dsimp only [t49775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83814_ok,t83815_ok,t83816_ok,t83817_ok]
  decide +kernel
def t49774 : CertTree := (.dual 13 [(1,p 0x54a4a0524e29262241482c418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t49774_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,8,2,0,7] [] [] t49774 = true := by
  decide +kernel
def t49773 : CertTree := (.dual 10000 [(556,p 0x54a4a0a94730939441c834618830c2),(277,p 0x54a4a0992730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t49773_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,0,2,0,7] [] [] t49773 = true := by
  decide +kernel
def t49772 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49772_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,0,2,0,7] [] [] t49772 = true := by
  decide +kernel
def t49771 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t49771_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,2,0,7] [8] [] t49771 = true := by
  decide +kernel
def t49770 : CertTree := (.advance 7 9 t83813)
theorem t49770_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,2,7,8] [] [] t49770 = true := by
  dsimp only [t49770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83813_ok]
  decide +kernel
def t49769 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e294622394834518828c2),(2,p 0x54a524529029471e31482c418820c2),(2,p 0x2a529229481a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t49769_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,8,2,7,0] [] [] t49769 = true := by
  decide +kernel
def t49768 : CertTree := (.dual 10003 [(556,p 0xa94a48a520a94730939441c834618830c2),(555,p 0x2a529229482641cc24418820c2),(5556,p 0x5294)] [])
theorem t49768_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,0,2,7,0] [] [] t49768 = true := by
  decide +kernel
def t49767 : CertTree := (.dual 5 [(1,p 0x15294914a41320e61a2948),(2,p 0xa528294a)] [])
theorem t49767_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,0,2,7,0] [] [] t49767 = true := by
  decide +kernel
def t49766 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t49766_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,2,7,0] [8] [] t49766 = true := by
  decide +kernel
def t49765 : CertTree := (.branch false t83809 [(1,t83810),(3,t83811),(6,t83812)])
theorem t49765_ok : checkTreeNode 11 72 9 [1,0,4,0,7,3,0,2,6,5] [] [] t49765 = true := by
  dsimp only [t49765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83809_ok,t83810_ok,t83811_ok,t83812_ok]
  decide +kernel
def t49764 : CertTree := (.advance 4 6 t83808)
theorem t49764_ok : checkTreeNode 11 72 9 [1,7,4,0,6,3,0,2,0,5] [] [] t49764 = true := by
  dsimp only [t49764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83808_ok]
  decide +kernel
def t49763 : CertTree := (.conflictDup 1 3 7 9)
theorem t49763_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,0,2,8,5] [] [] t49763 = true := by
  decide +kernel
def t49762 : CertTree := (.conflictDup 1 3 6 8)
theorem t49762_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,8,2,0,5] [] [] t49762 = true := by
  decide +kernel
def t49761 : CertTree := (.conflictDup 0 3 4 6)
theorem t49761_ok : checkTreeNode 11 72 9 [1,6,4,0,8,3,0,2,0,5] [] [] t49761 = true := by
  decide +kernel
def t49760 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49760_ok : checkTreeNode 11 72 9 [1,6,4,8,0,3,0,2,0,5] [] [] t49760 = true := by
  decide +kernel
def t49759 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49759_ok : checkTreeNode 11 72 9 [1,6,4,0,0,3,0,2,0,5] [8] [] t49759 = true := by
  decide +kernel
def t49758 : CertTree := (.conflictDup 5 7 8 10)
theorem t49758_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,8,2,5,6] [] [] t49758 = true := by
  decide +kernel
def t49757 : CertTree := (.conflictDup 4 6 8 10)
theorem t49757_ok : checkTreeNode 11 72 9 [1,0,4,0,8,3,0,2,5,6] [] [] t49757 = true := by
  decide +kernel
def t49756 : CertTree := (.branch false t83804 [(1,t83805),(4,t83806),(6,t83807)])
theorem t49756_ok : checkTreeNode 11 72 9 [1,0,4,8,0,3,0,2,5,6] [] [] t49756 = true := by
  dsimp only [t49756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83804_ok,t83805_ok,t83806_ok,t83807_ok]
  decide +kernel
def t49755 : CertTree := (.conflictDup 0 3 7 10)
theorem t49755_ok : checkTreeNode 11 72 9 [1,8,4,0,0,3,0,2,5,6] [] [] t49755 = true := by
  decide +kernel
def t49754 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t49754_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,0,2,5,6] [8] [] t49754 = true := by
  decide +kernel
def t49753 : CertTree := (.advance 4 6 t83803)
theorem t49753_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,2,5,8] [] [] t49753 = true := by
  dsimp only [t49753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83803_ok]
  decide +kernel
def t49752 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f1883162882),(2,p 0x2a5292294814a38d1483122082),(2,p 0x54a524529014840e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t49752_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,8,2,5,0] [] [] t49752 = true := by
  decide +kernel
def t49751 : CertTree := (.dual 30 [(1,p 0x54a524529054a39841ca1ce4162882),(2,p 0x2a529229482a41cc1ce5122082),(2,p 0x15294914a40f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t49751_ok : checkTreeNode 11 72 9 [1,0,4,8,6,3,0,2,5,0] [] [] t49751 = true := by
  decide +kernel
def t49750 : CertTree := (.conflictDup 0 2 4 6)
theorem t49750_ok : checkTreeNode 11 72 9 [1,8,4,0,6,3,0,2,5,0] [] [] t49750 = true := by
  decide +kernel
def t49749 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f1883162882),(2,p 0x15294914a41520e60e728d1483122082),(2,p 0x2a529229481e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t49749_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,2,5,0] [8] [] t49749 = true := by
  decide +kernel
def t49748 : CertTree := (.advance 7 9 t83802)
theorem t49748_ok : checkTreeNode 11 72 9 [1,0,4,0,5,3,0,2,7,6] [] [] t49748 = true := by
  dsimp only [t49748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83802_ok]
  decide +kernel
def t49747 : CertTree := (.conflictDup 0 3 7 9)
theorem t49747_ok : checkTreeNode 11 72 9 [1,5,4,0,0,3,0,2,8,7] [] [] t49747 = true := by
  decide +kernel
def t49746 : CertTree := (.conflictDup 0 3 6 8)
theorem t49746_ok : checkTreeNode 11 72 9 [1,5,4,0,0,3,8,2,0,7] [] [] t49746 = true := by
  decide +kernel
def t49745 : CertTree := (.advance 1 3 t83801)
theorem t49745_ok : checkTreeNode 11 72 9 [1,5,4,0,8,3,0,2,0,7] [] [] t49745 = true := by
  dsimp only [t49745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83801_ok]
  decide +kernel
def t49744 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t49744_ok : checkTreeNode 11 72 9 [1,5,4,8,0,3,0,2,0,7] [] [] t49744 = true := by
  decide +kernel
def t49743 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t49743_ok : checkTreeNode 11 72 9 [1,5,4,0,0,3,0,2,0,7] [8] [] t49743 = true := by
  decide +kernel
def t25392 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t25392_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,7,2,6,5] [] [] t25392 = true := by
  decide +kernel
def t25391 : CertTree := (.conflictDup 3 5 8 10)
theorem t25391_ok : checkTreeNode 11 72 8 [1,0,0,4,7,3,0,2,6,5] [] [] t25391 = true := by
  decide +kernel
def t25390 : CertTree := (.conflictDup 2 4 8 10)
theorem t25390_ok : checkTreeNode 11 72 8 [1,0,7,4,0,3,0,2,6,5] [] [] t25390 = true := by
  decide +kernel
def t25389 : CertTree := (.conflictDup 0 2 7 9)
theorem t25389_ok : checkTreeNode 11 72 8 [1,7,0,4,0,3,0,2,6,5] [] [] t25389 = true := by
  decide +kernel
def t25388 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25388_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,0,2,6,5] [7] [] t25388 = true := by
  decide +kernel
def t25387 : CertTree := (.branch false t49781 [(2,t49782),(4,t49783),(6,t49784),(8,t49785)])
theorem t25387_ok : checkTreeNode 11 72 8 [1,6,0,4,0,3,0,2,0,5] [] [] t25387 = true := by
  dsimp only [t25387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49781_ok,t49782_ok,t49783_ok,t49784_ok,t49785_ok]
  decide +kernel
def t25386 : CertTree := (.branch false t49776 [(1,t49777),(2,t49778),(4,t49779),(6,t49780)])
theorem t25386_ok : checkTreeNode 11 72 8 [1,0,0,4,0,3,0,2,5,6] [] [] t25386 = true := by
  dsimp only [t25386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49776_ok,t49777_ok,t49778_ok,t49779_ok,t49780_ok]
  decide +kernel
def t25385 : CertTree := (.branch false t49771 [(2,t49772),(4,t49773),(6,t49774),(8,t49775)])
theorem t25385_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,2,0,7] [] [] t25385 = true := by
  dsimp only [t25385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49771_ok,t49772_ok,t49773_ok,t49774_ok,t49775_ok]
  decide +kernel
def t25384 : CertTree := (.branch false t49766 [(2,t49767),(4,t49768),(6,t49769),(9,t49770)])
theorem t25384_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,2,7,0] [] [] t25384 = true := by
  dsimp only [t25384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49766_ok,t49767_ok,t49768_ok,t49769_ok,t49770_ok]
  decide +kernel
def t25383 : CertTree := (.dual 10002 [(357,p 0x1554a4a0524e292622394834518828c2),(714,p 0x1554a4a0524e25261e394824418820c2),(358,p 0x1554a4a04a4e25261e314824418820c2)] [])
theorem t25383_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,7,2,0,0] [] [] t25383 = true := by
  decide +kernel
def t25382 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t25382_ok : checkTreeNode 11 72 8 [1,5,0,4,7,3,0,2,0,0] [] [] t25382 = true := by
  decide +kernel
def t25381 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t25381_ok : checkTreeNode 11 72 8 [1,5,7,4,0,3,0,2,0,0] [] [] t25381 = true := by
  decide +kernel
def t25380 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t25380_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,2,0,0] [7] [] t25380 = true := by
  decide +kernel
def t25379 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t25379_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,7,2,6,5] [] [] t25379 = true := by
  decide +kernel
def t25378 : CertTree := (.advance 7 9 t49765)
theorem t25378_ok : checkTreeNode 11 72 8 [1,0,4,0,7,3,0,2,6,5] [] [] t25378 = true := by
  dsimp only [t25378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49765_ok]
  decide +kernel
def t25377 : CertTree := (.conflictDup 2 4 8 10)
theorem t25377_ok : checkTreeNode 11 72 8 [1,0,4,7,0,3,0,2,6,5] [] [] t25377 = true := by
  decide +kernel
def t25376 : CertTree := (.conflictDup 1 3 8 10)
theorem t25376_ok : checkTreeNode 11 72 8 [1,7,4,0,0,3,0,2,6,5] [] [] t25376 = true := by
  decide +kernel
def t25375 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t25375_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,0,2,6,5] [7] [] t25375 = true := by
  decide +kernel
def t25374 : CertTree := (.conflictDup 4 6 7 9)
theorem t25374_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,2,7,5] [] [] t25374 = true := by
  decide +kernel
def t25373 : CertTree := (.conflictDup 4 6 6 8)
theorem t25373_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,7,2,0,5] [] [] t25373 = true := by
  decide +kernel
def t25372 : CertTree := (.dual 4 [(1,p 0xa94941120e60e1882)] [])
theorem t25372_ok : checkTreeNode 11 72 8 [1,0,4,7,6,3,0,2,0,5] [] [] t25372 = true := by
  decide +kernel
def t25371 : CertTree := (.advance 0 2 t49764)
theorem t25371_ok : checkTreeNode 11 72 8 [1,7,4,0,6,3,0,2,0,5] [] [] t25371 = true := by
  dsimp only [t25371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49764_ok]
  decide +kernel
def t25370 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25370_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,2,0,5] [7] [] t25370 = true := by
  decide +kernel
def t25369 : CertTree := (.branch false t49759 [(3,t49760),(4,t49761),(6,t49762),(8,t49763)])
theorem t25369_ok : checkTreeNode 11 72 8 [1,6,4,0,0,3,0,2,0,5] [] [] t25369 = true := by
  dsimp only [t25369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49759_ok,t49760_ok,t49761_ok,t49762_ok,t49763_ok]
  decide +kernel
def t25368 : CertTree := (.branch false t49754 [(1,t49755),(3,t49756),(4,t49757),(6,t49758)])
theorem t25368_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,0,2,5,6] [] [] t25368 = true := by
  dsimp only [t25368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49754_ok,t49755_ok,t49756_ok,t49757_ok,t49758_ok]
  decide +kernel
def t25367 : CertTree := (.branch false t49749 [(1,t49750),(3,t49751),(6,t49752),(9,t49753)])
theorem t25367_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,2,5,0] [] [] t25367 = true := by
  dsimp only [t25367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49749_ok,t49750_ok,t49751_ok,t49752_ok,t49753_ok]
  decide +kernel
def t25366 : CertTree := (.advance 4 6 t49748)
theorem t25366_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,0,2,7,6] [] [] t25366 = true := by
  dsimp only [t25366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49748_ok]
  decide +kernel
def t25365 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t25365_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,7,2,0,6] [] [] t25365 = true := by
  decide +kernel
def t25364 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t25364_ok : checkTreeNode 11 72 8 [1,0,4,7,5,3,0,2,0,6] [] [] t25364 = true := by
  decide +kernel
def t25363 : CertTree := (.conflictDup 0 2 4 6)
theorem t25363_ok : checkTreeNode 11 72 8 [1,7,4,0,5,3,0,2,0,6] [] [] t25363 = true := by
  decide +kernel
def t25362 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t25362_ok : checkTreeNode 11 72 8 [1,0,4,0,5,3,0,2,0,6] [7] [] t25362 = true := by
  decide +kernel
def t25361 : CertTree := (.branch false t49743 [(3,t49744),(4,t49745),(6,t49746),(8,t49747)])
theorem t25361_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,0,2,0,7] [] [] t25361 = true := by
  dsimp only [t25361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49743_ok,t49744_ok,t49745_ok,t49746_ok,t49747_ok]
  decide +kernel
def t25360 : CertTree := (.conflictDup 1 3 7 9)
theorem t25360_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,0,2,7,0] [] [] t25360 = true := by
  decide +kernel
def t25359 : CertTree := (.conflictDup 1 3 6 8)
theorem t25359_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,7,2,0,0] [] [] t25359 = true := by
  decide +kernel
def t25358 : CertTree := (.conflictDup 0 3 4 6)
theorem t25358_ok : checkTreeNode 11 72 8 [1,5,4,0,7,3,0,2,0,0] [] [] t25358 = true := by
  decide +kernel
def t25357 : CertTree := (.dual 4 [(1,p 0x2aa94941120e61a3148)] [])
theorem t25357_ok : checkTreeNode 11 72 8 [1,5,4,7,0,3,0,2,0,0] [] [] t25357 = true := by
  decide +kernel
def t25356 : CertTree := (.dual 30 [(1,p 0x2aa94941528e62278c41852082902),(2,p 0x2aa94941520e61e68a41842082102),(2,p 0x2aa94940f1ce61a2908),(1,p 0x2a52521ce7162108),(9,p 0x5294)] [])
theorem t25356_ok : checkTreeNode 11 72 8 [1,5,4,0,0,3,0,2,0,0] [7] [] t25356 = true := by
  decide +kernel
def t10289 : CertTree := (.branch false t25388 [(1,t25389),(2,t25390),(4,t25391),(6,t25392)])
theorem t10289_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,2,6,5] [] [] t10289 = true := by
  dsimp only [t10289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25388_ok,t25389_ok,t25390_ok,t25391_ok,t25392_ok]
  decide +kernel
def t10288 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t10288_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,6,2,0,5] [] [] t10288 = true := by
  decide +kernel
def t10287 : CertTree := (.dual 9999 [(769,p 0xa94941528e612728839069a3082),(769,p 0x5494a038a1082),(193,p 0x1525280a1082),(192,p 0x25290a1082)] [])
theorem t10287_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,0,2,0,5] [] [] t10287 = true := by
  decide +kernel
def t10286 : CertTree := (.dual 6 [(1,p 0xa94941324e61a314818a3122082)] [])
theorem t10286_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,0,2,0,5] [] [] t10286 = true := by
  decide +kernel
def t10285 : CertTree := (.advance 0 2 t25387)
theorem t10285_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,0,2,0,5] [] [] t10285 = true := by
  dsimp only [t10285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25387_ok]
  decide +kernel
def t10284 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t10284_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,2,0,5] [6] [] t10284 = true := by
  decide +kernel
def t10283 : CertTree := (.advance 7 9 t25386)
theorem t10283_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,2,5,6] [] [] t10283 = true := by
  dsimp only [t10283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25386_ok]
  decide +kernel
def t10282 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t10282_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,6,2,5,0] [] [] t10282 = true := by
  decide +kernel
def t10281 : CertTree := (.dual 9998 [(714,p 0x15294914a41528e614728839069a3082),(1429,p 0xa52838a1082)] [])
theorem t10281_ok : checkTreeNode 11 72 7 [1,0,0,4,6,3,0,2,5,0] [] [] t10281 = true := by
  decide +kernel
def t10280 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10280_ok : checkTreeNode 11 72 7 [1,0,6,4,0,3,0,2,5,0] [] [] t10280 = true := by
  decide +kernel
def t10279 : CertTree := (.conflictDup 0 2 7 9)
theorem t10279_ok : checkTreeNode 11 72 7 [1,6,0,4,0,3,0,2,5,0] [] [] t10279 = true := by
  decide +kernel
def t10278 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t10278_ok : checkTreeNode 11 72 7 [1,0,0,4,0,3,0,2,5,0] [6] [] t10278 = true := by
  decide +kernel
def t10277 : CertTree := (.branch false t25380 [(2,t25381),(4,t25382),(6,t25383),(8,t25384),(9,t25385)])
theorem t10277_ok : checkTreeNode 11 72 7 [1,5,0,4,0,3,0,2,0,0] [] [] t10277 = true := by
  dsimp only [t10277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25380_ok,t25381_ok,t25382_ok,t25383_ok,t25384_ok,t25385_ok]
  decide +kernel
def t10276 : CertTree := (.branch false t25375 [(1,t25376),(3,t25377),(4,t25378),(6,t25379)])
theorem t10276_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,2,6,5] [] [] t10276 = true := by
  dsimp only [t10276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25375_ok,t25376_ok,t25377_ok,t25378_ok,t25379_ok]
  decide +kernel
def t10275 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c44f1483122082),(1,p 0x525234910830e1882)] [])
theorem t10275_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,6,2,0,5] [] [] t10275 = true := by
  decide +kernel
def t10274 : CertTree := (.branch false t25370 [(1,t25371),(3,t25372),(6,t25373),(8,t25374)])
theorem t10274_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,0,2,0,5] [] [] t10274 = true := by
  dsimp only [t10274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25370_ok,t25371_ok,t25372_ok,t25373_ok,t25374_ok]
  decide +kernel
def t10273 : CertTree := (.dual 6 [(1,p 0xa94941324e61a314818a3122082)] [])
theorem t10273_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,0,2,0,5] [] [] t10273 = true := by
  decide +kernel
def t10272 : CertTree := (.advance 0 2 t25369)
theorem t10272_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,0,2,0,5] [] [] t10272 = true := by
  dsimp only [t10272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25369_ok]
  decide +kernel
def t10271 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t10271_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,2,0,5] [6] [] t10271 = true := by
  decide +kernel
def t10270 : CertTree := (.advance 7 9 t25368)
theorem t10270_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,2,5,6] [] [] t10270 = true := by
  dsimp only [t10270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25368_ok]
  decide +kernel
def t10269 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t10269_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,6,2,5,0] [] [] t10269 = true := by
  decide +kernel
def t10268 : CertTree := (.advance 7 9 t25367)
theorem t10268_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,0,2,5,0] [] [] t10268 = true := by
  dsimp only [t10268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25367_ok]
  decide +kernel
def t10267 : CertTree := (.dual 10002 [(1667,p 0x15294914a41324e61a314818a3122082),(5000,p 0x5294)] [])
theorem t10267_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,0,2,5,0] [] [] t10267 = true := by
  decide +kernel
def t10266 : CertTree := (.conflictDup 0 2 7 9)
theorem t10266_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,0,2,5,0] [] [] t10266 = true := by
  decide +kernel
def t10265 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc44f1883162882),(2,p 0x2a529229482a41cc3cd1483122082),(2,p 0xa94a48a52078e730d14840e1882),(1,p 0x1529490e738b10840a1082),(9,p 0x5294)] [])
theorem t10265_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,2,5,0] [6] [] t10265 = true := by
  decide +kernel
def t10264 : CertTree := (.branch false t25362 [(1,t25363),(3,t25364),(6,t25365),(8,t25366)])
theorem t10264_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,2,0,6] [] [] t10264 = true := by
  dsimp only [t10264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25362_ok,t25363_ok,t25364_ok,t25365_ok,t25366_ok]
  decide +kernel
def t10263 : CertTree := (.conflictDup 4 6 7 9)
theorem t10263_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,2,6,0] [] [] t10263 = true := by
  decide +kernel
def t10262 : CertTree := (.conflictDup 4 6 6 8)
theorem t10262_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,6,2,0,0] [] [] t10262 = true := by
  decide +kernel
def t10261 : CertTree := (.dual 30 [(1,p 0xaaa525054a39841ca1ce4162882),(2,p 0x55529282a41cc1ce5122082),(2,p 0x2aa94940f1ce60e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t10261_ok : checkTreeNode 11 72 7 [1,0,4,6,5,3,0,2,0,0] [] [] t10261 = true := by
  decide +kernel
def t10260 : CertTree := (.dual 9999 [(714,p 0x1554a4a0a94730a39488c41862083102),(2857,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t10260_ok : checkTreeNode 11 72 7 [1,6,4,0,5,3,0,2,0,0] [] [] t10260 = true := by
  decide +kernel
def t10259 : CertTree := (.dual 30 [(1,p 0x2aa94941528e610728f1883162882),(2,p 0x2aa94941520e60e728d1483122082),(2,p 0x55529281e39cc14840e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t10259_ok : checkTreeNode 11 72 7 [1,0,4,0,5,3,0,2,0,0] [6] [] t10259 = true := by
  decide +kernel
def t10258 : CertTree := (.branch false t25356 [(3,t25357),(4,t25358),(6,t25359),(8,t25360),(9,t25361)])
theorem t10258_ok : checkTreeNode 11 72 7 [1,5,4,0,0,3,0,2,0,0] [] [] t10258 = true := by
  dsimp only [t10258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25356_ok,t25357_ok,t25358_ok,t25359_ok,t25360_ok,t25361_ok]
  decide +kernel
def t3233 : CertTree := (.branch false t10284 [(1,t10285),(2,t10286),(4,t10287),(6,t10288),(8,t10289)])
theorem t3233_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,2,0,5] [] [] t3233 = true := by
  dsimp only [t3233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10284_ok,t10285_ok,t10286_ok,t10287_ok,t10288_ok,t10289_ok]
  decide +kernel
def t3232 : CertTree := (.branch false t10278 [(1,t10279),(2,t10280),(4,t10281),(6,t10282),(9,t10283)])
theorem t3232_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,2,5,0] [] [] t3232 = true := by
  dsimp only [t3232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10278_ok,t10279_ok,t10280_ok,t10281_ok,t10282_ok,t10283_ok]
  decide +kernel
def t3231 : CertTree := (.dual 8 [(1,p 0x2aa94940a49c4a4c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t3231_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,5,2,0,0] [] [] t3231 = true := by
  decide +kernel
def t3230 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614728839069a3082),(1429,p 0x154c94a038a1082),(4286,p 0x5294)] [])
theorem t3230_ok : checkTreeNode 11 72 6 [1,0,0,4,5,3,0,2,0,0] [] [] t3230 = true := by
  decide +kernel
def t3229 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t3229_ok : checkTreeNode 11 72 6 [1,0,5,4,0,3,0,2,0,0] [] [] t3229 = true := by
  decide +kernel
def t3228 : CertTree := (.advance 0 2 t10277)
theorem t3228_ok : checkTreeNode 11 72 6 [1,5,0,4,0,3,0,2,0,0] [] [] t3228 = true := by
  dsimp only [t3228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10277_ok]
  decide +kernel
def t3227 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t3227_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,2,0,0] [5] [] t3227 = true := by
  decide +kernel
def t3226 : CertTree := (.branch false t10271 [(1,t10272),(3,t10273),(4,t10274),(6,t10275),(8,t10276)])
theorem t3226_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,2,0,5] [] [] t3226 = true := by
  dsimp only [t3226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10271_ok,t10272_ok,t10273_ok,t10274_ok,t10275_ok,t10276_ok]
  decide +kernel
def t3225 : CertTree := (.branch false t10265 [(1,t10266),(3,t10267),(4,t10268),(6,t10269),(9,t10270)])
theorem t3225_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,2,5,0] [] [] t3225 = true := by
  dsimp only [t3225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10265_ok,t10266_ok,t10267_ok,t10268_ok,t10269_ok,t10270_ok]
  decide +kernel
def t3224 : CertTree := (.dual 10000 [(714,p 0x2aa94940a49c524c44f1c83122082),(1429,p 0x2a525234910830e1882),(1428,p 0x2a4a52)] [])
theorem t3224_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,5,2,0,0] [] [] t3224 = true := by
  decide +kernel
def t3223 : CertTree := (.branch false t10259 [(1,t10260),(3,t10261),(6,t10262),(8,t10263),(9,t10264)])
theorem t3223_ok : checkTreeNode 11 72 6 [1,0,4,0,5,3,0,2,0,0] [] [] t3223 = true := by
  dsimp only [t3223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10259_ok,t10260_ok,t10261_ok,t10262_ok,t10263_ok,t10264_ok]
  decide +kernel
def t3222 : CertTree := (.dual 10002 [(833,p 0x2aa94941520e61e314818a3122082),(834,p 0x2aa94941320e61a314814a3122082),(416,p 0xaa64a50)] [])
theorem t3222_ok : checkTreeNode 11 72 6 [1,0,4,5,0,3,0,2,0,0] [] [] t3222 = true := by
  decide +kernel
def t3221 : CertTree := (.advance 0 2 t10258)
theorem t3221_ok : checkTreeNode 11 72 6 [1,5,4,0,0,3,0,2,0,0] [] [] t3221 = true := by
  dsimp only [t3221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10258_ok]
  decide +kernel
def t3220 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44f1883162882),(2,p 0x55529282a41cc3cd1483122082),(2,p 0x1554a4a078e730d14840e1882),(1,p 0x1529290e738b10840a1082),(9,p 0x5294)] [])
theorem t3220_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,2,0,0] [5] [] t3220 = true := by
  decide +kernel
def t704 : CertTree := (.branch false t3227 [(1,t3228),(2,t3229),(4,t3230),(6,t3231),(8,t3232),(9,t3233)])
theorem t704_ok : checkTreeNode 11 72 5 [1,0,0,4,0,3,0,2,0,0] [] [] t704 = true := by
  dsimp only [t704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3227_ok,t3228_ok,t3229_ok,t3230_ok,t3231_ok,t3232_ok,t3233_ok]
  decide +kernel
def t703 : CertTree := (.branch false t3220 [(1,t3221),(3,t3222),(4,t3223),(6,t3224),(8,t3225),(9,t3226)])
theorem t703_ok : checkTreeNode 11 72 5 [1,0,4,0,0,3,0,2,0,0] [] [] t703 = true := by
  dsimp only [t703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3220_ok,t3221_ok,t3222_ok,t3223_ok,t3224_ok,t3225_ok,t3226_ok]
  decide +kernel
end Pure11L72
