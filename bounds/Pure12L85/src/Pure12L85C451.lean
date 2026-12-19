import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211125 : CertTree := (.conflictDup 3 6 8 11)
theorem t211125_ok : checkTreeNode 12 85 19 [1,2,13,11,8,9,5,7,18,4,6] [] [] t211125 = true := by
  decide +kernel
def t211124 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211124_ok : checkTreeNode 12 85 19 [1,2,13,11,8,9,5,7,0,4,6] [18] [] t211124 = true := by
  decide +kernel
def t210925 : CertTree := (.branch false t211124 [(8,t211125)])
theorem t210925_ok : checkTreeNode 12 85 18 [1,2,13,11,8,9,5,7,0,4,6] [] [] t210925 = true := by
  dsimp only [t210925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211124_ok,t211125_ok]
  decide +kernel
def t210203 : CertTree := (.advance 4 6 t210925)
theorem t210203_ok : checkTreeNode 12 85 17 [1,2,13,11,8,9,5,7,0,4,6] [] [] t210203 = true := by
  dsimp only [t210203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210925_ok]
  decide +kernel
def t208163 : CertTree := (.advance 0 3 t210203)
theorem t208163_ok : checkTreeNode 12 85 16 [1,2,13,11,8,9,5,7,0,4,6] [] [] t208163 = true := by
  dsimp only [t208163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210203_ok]
  decide +kernel
def t201708 : CertTree := (.conflictDup 4 7 7 10)
theorem t201708_ok : checkTreeNode 12 85 15 [1,2,0,9,12,8,5,14,7,4,6] [] [] t201708 = true := by
  decide +kernel
def t201707 : CertTree := (.conflictDup 0 3 8 11)
theorem t201707_ok : checkTreeNode 12 85 15 [1,2,14,9,12,8,5,0,7,4,6] [] [] t201707 = true := by
  decide +kernel
def t201706 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201706_ok : checkTreeNode 12 85 15 [1,2,0,9,12,8,5,0,7,4,6] [14] [] t201706 = true := by
  decide +kernel
def t201705 : CertTree := (.advance 1 3 t208163)
theorem t201705_ok : checkTreeNode 12 85 15 [1,2,13,11,8,9,5,7,0,4,6] [] [] t201705 = true := by
  dsimp only [t201705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208163_ok]
  decide +kernel
def t186822 : CertTree := (.branch false t201706 [(2,t201707),(7,t201708)])
theorem t186822_ok : checkTreeNode 12 85 14 [1,2,0,9,12,8,5,0,7,4,6] [] [] t186822 = true := by
  dsimp only [t186822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201706_ok,t201707_ok,t201708_ok]
  decide +kernel
def t186821 : CertTree := (.conflictDup 3 5 7 9)
theorem t186821_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,5,13,7,4,6] [] [] t186821 = true := by
  decide +kernel
def t186820 : CertTree := (.conflictDup 2 4 4 6)
theorem t186820_ok : checkTreeNode 12 85 14 [1,2,13,8,12,9,5,0,7,4,6] [] [] t186820 = true := by
  decide +kernel
def t186819 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186819_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,5,0,7,4,6] [13] [] t186819 = true := by
  decide +kernel
def t186818 : CertTree := (.conflictDup 4 6 8 10)
theorem t186818_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,5,7,13,4,6] [] [] t186818 = true := by
  decide +kernel
def t186817 : CertTree := (.advance 5 7 t201705)
theorem t186817_ok : checkTreeNode 12 85 14 [1,2,13,11,8,9,5,7,0,4,6] [] [] t186817 = true := by
  dsimp only [t186817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201705_ok]
  decide +kernel
def t186816 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186816_ok : checkTreeNode 12 85 14 [1,2,0,11,8,9,5,7,0,4,6] [13] [] t186816 = true := by
  decide +kernel
def t186815 : CertTree := (.conflictDup 4 6 7 9)
theorem t186815_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,5,7,13,4,6] [] [] t186815 = true := by
  decide +kernel
def t186814 : CertTree := (.conflictDup 2 4 5 8)
theorem t186814_ok : checkTreeNode 12 85 14 [1,2,13,8,11,9,5,7,0,4,6] [] [] t186814 = true := by
  decide +kernel
def t186813 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186813_ok : checkTreeNode 12 85 14 [1,2,0,8,11,9,5,7,0,4,6] [13] [] t186813 = true := by
  decide +kernel
def t186812 : CertTree := (.conflictDup 3 6 7 10)
theorem t186812_ok : checkTreeNode 12 85 14 [1,2,0,11,8,7,5,9,13,4,6] [] [] t186812 = true := by
  decide +kernel
def t186811 : CertTree := (.conflictDup 1 3 4 6)
theorem t186811_ok : checkTreeNode 12 85 14 [1,2,13,11,8,7,5,9,0,4,6] [] [] t186811 = true := by
  decide +kernel
def t186810 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186810_ok : checkTreeNode 12 85 14 [1,2,0,11,8,7,5,9,0,4,6] [13] [] t186810 = true := by
  decide +kernel
def t186809 : CertTree := (.conflictDup 5 8 8 11)
theorem t186809_ok : checkTreeNode 12 85 14 [1,2,0,9,8,7,5,11,13,4,6] [] [] t186809 = true := by
  decide +kernel
def t186808 : CertTree := (.conflictDup 0 3 6 8)
theorem t186808_ok : checkTreeNode 12 85 14 [1,2,13,9,8,7,5,11,0,4,6] [] [] t186808 = true := by
  decide +kernel
def t186807 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186807_ok : checkTreeNode 12 85 14 [1,2,0,9,8,7,5,11,0,4,6] [13] [] t186807 = true := by
  decide +kernel
def t186806 : CertTree := (.conflictDup 4 7 8 11)
theorem t186806_ok : checkTreeNode 12 85 14 [1,2,0,8,11,7,5,9,13,4,6] [] [] t186806 = true := by
  decide +kernel
def t186805 : CertTree := (.conflictDup 2 4 5 8)
theorem t186805_ok : checkTreeNode 12 85 14 [1,2,13,8,11,7,5,9,0,4,6] [] [] t186805 = true := by
  decide +kernel
def t186804 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t186804_ok : checkTreeNode 12 85 14 [1,2,0,8,11,7,5,9,0,4,6] [13] [] t186804 = true := by
  decide +kernel
def t158118 : CertTree := (.conflictDup 6 8 8 11)
theorem t158118_ok : checkTreeNode 12 85 13 [1,2,0,9,0,8,5,12,7,4,6] [] [] t158118 = true := by
  decide +kernel
def t158117 : CertTree := (.advance 5 7 t186822)
theorem t158117_ok : checkTreeNode 12 85 13 [1,2,0,9,12,8,5,0,7,4,6] [] [] t158117 = true := by
  dsimp only [t158117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186822_ok]
  decide +kernel
def t158116 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t158116_ok : checkTreeNode 12 85 13 [1,2,12,9,0,8,5,0,7,4,6] [] [] t158116 = true := by
  decide +kernel
def t158115 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158115_ok : checkTreeNode 12 85 13 [1,2,0,9,0,8,5,0,7,4,6] [12] [] t158115 = true := by
  decide +kernel
def t158114 : CertTree := (.conflictDup 6 8 8 11)
theorem t158114_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,5,12,7,4,6] [] [] t158114 = true := by
  decide +kernel
def t158113 : CertTree := (.branch false t186819 [(2,t186820),(7,t186821)])
theorem t158113_ok : checkTreeNode 12 85 13 [1,2,0,8,12,9,5,0,7,4,6] [] [] t158113 = true := by
  dsimp only [t158113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186819_ok,t186820_ok,t186821_ok]
  decide +kernel
def t158112 : CertTree := (.conflictDup 1 3 5 7)
theorem t158112_ok : checkTreeNode 12 85 13 [1,2,12,8,0,9,5,0,7,4,6] [] [] t158112 = true := by
  decide +kernel
def t158111 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t158111_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,5,0,7,4,6] [12] [] t158111 = true := by
  decide +kernel
def t158110 : CertTree := (.branch false t186816 [(2,t186817),(8,t186818)])
theorem t158110_ok : checkTreeNode 12 85 13 [1,2,0,11,8,9,5,7,0,4,6] [] [] t158110 = true := by
  dsimp only [t158110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186816_ok,t186817_ok,t186818_ok]
  decide +kernel
def t158109 : CertTree := (.branch false t186813 [(2,t186814),(8,t186815)])
theorem t158109_ok : checkTreeNode 12 85 13 [1,2,0,8,11,9,5,7,0,4,6] [] [] t158109 = true := by
  dsimp only [t158109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186813_ok,t186814_ok,t186815_ok]
  decide +kernel
def t158108 : CertTree := (.branch false t186810 [(2,t186811),(8,t186812)])
theorem t158108_ok : checkTreeNode 12 85 13 [1,2,0,11,8,7,5,9,0,4,6] [] [] t158108 = true := by
  dsimp only [t158108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186810_ok,t186811_ok,t186812_ok]
  decide +kernel
def t158107 : CertTree := (.branch false t186807 [(2,t186808),(8,t186809)])
theorem t158107_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,5,11,0,4,6] [] [] t158107 = true := by
  dsimp only [t158107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186807_ok,t186808_ok,t186809_ok]
  decide +kernel
def t158106 : CertTree := (.branch false t186804 [(2,t186805),(8,t186806)])
theorem t158106_ok : checkTreeNode 12 85 13 [1,2,0,8,11,7,5,9,0,4,6] [] [] t158106 = true := by
  dsimp only [t158106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186804_ok,t186805_ok,t186806_ok]
  decide +kernel
def t158105 : CertTree := (.conflictDup 5 8 8 11)
theorem t158105_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,5,8,12,4,6] [] [] t158105 = true := by
  decide +kernel
def t158104 : CertTree := (.conflictDup 1 3 5 7)
theorem t158104_ok : checkTreeNode 12 85 13 [1,2,12,11,7,9,5,8,0,4,6] [] [] t158104 = true := by
  decide +kernel
def t158103 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158103_ok : checkTreeNode 12 85 13 [1,2,0,11,7,9,5,8,0,4,6] [12] [] t158103 = true := by
  decide +kernel
def t158102 : CertTree := (.conflictDup 5 8 8 11)
theorem t158102_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,5,9,12,4,6] [] [] t158102 = true := by
  decide +kernel
def t158101 : CertTree := (.conflictDup 1 3 6 8)
theorem t158101_ok : checkTreeNode 12 85 13 [1,2,12,11,7,8,5,9,0,4,6] [] [] t158101 = true := by
  decide +kernel
def t158100 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158100_ok : checkTreeNode 12 85 13 [1,2,0,11,7,8,5,9,0,4,6] [12] [] t158100 = true := by
  decide +kernel
def t158099 : CertTree := (.conflictDup 3 7 7 11)
theorem t158099_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,5,12,9,4,6] [] [] t158099 = true := by
  decide +kernel
def t158098 : CertTree := (.conflictDup 0 4 4 7)
theorem t158098_ok : checkTreeNode 12 85 13 [1,2,12,8,7,11,5,0,9,4,6] [] [] t158098 = true := by
  decide +kernel
def t158097 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158097_ok : checkTreeNode 12 85 13 [1,2,0,8,7,11,5,0,9,4,6] [12] [] t158097 = true := by
  decide +kernel
def t158096 : CertTree := (.conflictDup 5 8 8 11)
theorem t158096_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,5,8,12,4,6] [] [] t158096 = true := by
  decide +kernel
def t158095 : CertTree := (.conflictDup 0 4 5 8)
theorem t158095_ok : checkTreeNode 12 85 13 [1,2,12,7,11,9,5,8,0,4,6] [] [] t158095 = true := by
  decide +kernel
def t158094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158094_ok : checkTreeNode 12 85 13 [1,2,0,7,11,9,5,8,0,4,6] [12] [] t158094 = true := by
  decide +kernel
def t158093 : CertTree := (.conflictDup 5 8 8 11)
theorem t158093_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,5,9,12,4,6] [] [] t158093 = true := by
  decide +kernel
def t158092 : CertTree := (.conflictDup 1 3 6 8)
theorem t158092_ok : checkTreeNode 12 85 13 [1,2,12,7,11,8,5,9,0,4,6] [] [] t158092 = true := by
  decide +kernel
def t158091 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158091_ok : checkTreeNode 12 85 13 [1,2,0,7,11,8,5,9,0,4,6] [12] [] t158091 = true := by
  decide +kernel
def t158090 : CertTree := (.conflictDup 4 6 6 8)
theorem t158090_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,5,12,11,4,6] [] [] t158090 = true := by
  decide +kernel
def t158089 : CertTree := (.conflictDup 1 4 8 11)
theorem t158089_ok : checkTreeNode 12 85 13 [1,2,12,7,9,8,5,0,11,4,6] [] [] t158089 = true := by
  decide +kernel
def t158088 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158088_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,5,0,11,4,6] [12] [] t158088 = true := by
  decide +kernel
def t158087 : CertTree := (.conflictDup 4 7 8 11)
theorem t158087_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,5,11,12,4,6] [] [] t158087 = true := by
  decide +kernel
def t158086 : CertTree := (.conflictDup 1 3 5 7)
theorem t158086_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,5,11,0,4,6] [] [] t158086 = true := by
  decide +kernel
def t158085 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158085_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,5,11,0,4,6] [12] [] t158085 = true := by
  decide +kernel
def t118512 : CertTree := (.branch false t158115 [(2,t158116),(4,t158117),(7,t158118)])
theorem t118512_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,5,0,7,4,6] [] [] t118512 = true := by
  dsimp only [t118512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158115_ok,t158116_ok,t158117_ok,t158118_ok]
  decide +kernel
def t118511 : CertTree := (.branch false t158111 [(2,t158112),(4,t158113),(7,t158114)])
theorem t118511_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,0,7,4,6] [] [] t118511 = true := by
  dsimp only [t118511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158111_ok,t158112_ok,t158113_ok,t158114_ok]
  decide +kernel
def t118510 : CertTree := (.conflictDup 4 7 7 10)
theorem t118510_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,5,7,11,4,6] [] [] t118510 = true := by
  decide +kernel
def t118509 : CertTree := (.conflictDup 3 5 5 8)
theorem t118509_ok : checkTreeNode 12 85 12 [1,2,0,11,9,8,5,7,0,4,6] [] [] t118509 = true := by
  decide +kernel
def t118508 : CertTree := (.conflictDup 1 3 5 7)
theorem t118508_ok : checkTreeNode 12 85 12 [1,2,11,0,9,8,5,7,0,4,6] [] [] t118508 = true := by
  decide +kernel
def t118507 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118507_ok : checkTreeNode 12 85 12 [1,2,0,0,9,8,5,7,0,4,6] [11] [] t118507 = true := by
  decide +kernel
def t118506 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118506_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,5,7,11,4,6] [] [] t118506 = true := by
  decide +kernel
def t118505 : CertTree := (.conflictDup 3 5 5 8)
theorem t118505_ok : checkTreeNode 12 85 12 [1,2,0,9,11,8,5,7,0,4,6] [] [] t118505 = true := by
  decide +kernel
def t118504 : CertTree := (.conflictDup 2 4 5 8)
theorem t118504_ok : checkTreeNode 12 85 12 [1,2,11,9,0,8,5,7,0,4,6] [] [] t118504 = true := by
  decide +kernel
def t118503 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118503_ok : checkTreeNode 12 85 12 [1,2,0,9,0,8,5,7,0,4,6] [11] [] t118503 = true := by
  decide +kernel
def t118502 : CertTree := (.conflictDup 5 8 8 11)
theorem t118502_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,5,7,11,4,6] [] [] t118502 = true := by
  decide +kernel
def t118501 : CertTree := (.advance 6 8 t158110)
theorem t118501_ok : checkTreeNode 12 85 12 [1,2,0,11,8,9,5,7,0,4,6] [] [] t118501 = true := by
  dsimp only [t118501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158110_ok]
  decide +kernel
def t118500 : CertTree := (.conflictDup 0 3 5 7)
theorem t118500_ok : checkTreeNode 12 85 12 [1,2,11,0,8,9,5,7,0,4,6] [] [] t118500 = true := by
  decide +kernel
def t118499 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118499_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,5,7,0,4,6] [11] [] t118499 = true := by
  decide +kernel
def t118498 : CertTree := (.conflictDup 5 8 8 11)
theorem t118498_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,7,11,4,6] [] [] t118498 = true := by
  decide +kernel
def t118497 : CertTree := (.advance 6 8 t158109)
theorem t118497_ok : checkTreeNode 12 85 12 [1,2,0,8,11,9,5,7,0,4,6] [] [] t118497 = true := by
  dsimp only [t118497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158109_ok]
  decide +kernel
def t118496 : CertTree := (.conflictDup 1 4 5 8)
theorem t118496_ok : checkTreeNode 12 85 12 [1,2,11,8,0,9,5,7,0,4,6] [] [] t118496 = true := by
  decide +kernel
def t118495 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118495_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,5,7,0,4,6] [11] [] t118495 = true := by
  decide +kernel
def t118494 : CertTree := (.conflictDup 4 7 8 11)
theorem t118494_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,5,8,11,4,6] [] [] t118494 = true := by
  decide +kernel
def t118493 : CertTree := (.conflictDup 3 5 5 8)
theorem t118493_ok : checkTreeNode 12 85 12 [1,2,0,11,9,7,5,8,0,4,6] [] [] t118493 = true := by
  decide +kernel
def t118492 : CertTree := (.conflictDup 1 3 6 8)
theorem t118492_ok : checkTreeNode 12 85 12 [1,2,11,0,9,7,5,8,0,4,6] [] [] t118492 = true := by
  decide +kernel
def t118491 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118491_ok : checkTreeNode 12 85 12 [1,2,0,0,9,7,5,8,0,4,6] [11] [] t118491 = true := by
  decide +kernel
def t118490 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t118490_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,5,8,11,4,6] [] [] t118490 = true := by
  decide +kernel
def t118489 : CertTree := (.conflictDup 3 5 5 8)
theorem t118489_ok : checkTreeNode 12 85 12 [1,2,0,9,11,7,5,8,0,4,6] [] [] t118489 = true := by
  decide +kernel
def t118488 : CertTree := (.conflictDup 1 3 6 8)
theorem t118488_ok : checkTreeNode 12 85 12 [1,2,11,9,0,7,5,8,0,4,6] [] [] t118488 = true := by
  decide +kernel
def t118487 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118487_ok : checkTreeNode 12 85 12 [1,2,0,9,0,7,5,8,0,4,6] [11] [] t118487 = true := by
  decide +kernel
def t118486 : CertTree := (.conflictDup 4 7 7 9)
theorem t118486_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,5,11,9,4,6] [] [] t118486 = true := by
  decide +kernel
def t118485 : CertTree := (.conflictDup 3 5 8 11)
theorem t118485_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,5,0,9,4,6] [] [] t118485 = true := by
  decide +kernel
def t118484 : CertTree := (.conflictDup 1 3 8 10)
theorem t118484_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,5,0,9,4,6] [] [] t118484 = true := by
  decide +kernel
def t118483 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t118483_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,5,0,9,4,6] [11] [] t118483 = true := by
  decide +kernel
def t118482 : CertTree := (.conflictDup 5 8 8 11)
theorem t118482_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,5,9,11,4,6] [] [] t118482 = true := by
  decide +kernel
def t118481 : CertTree := (.advance 5 7 t158108)
theorem t118481_ok : checkTreeNode 12 85 12 [1,2,0,11,8,7,5,9,0,4,6] [] [] t118481 = true := by
  dsimp only [t118481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158108_ok]
  decide +kernel
def t118480 : CertTree := (.conflictDup 0 3 6 8)
theorem t118480_ok : checkTreeNode 12 85 12 [1,2,11,0,8,7,5,9,0,4,6] [] [] t118480 = true := by
  decide +kernel
def t118479 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118479_ok : checkTreeNode 12 85 12 [1,2,0,0,8,7,5,9,0,4,6] [11] [] t118479 = true := by
  decide +kernel
def t118478 : CertTree := (.conflictDup 4 6 8 10)
theorem t118478_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,5,0,11,4,6] [] [] t118478 = true := by
  decide +kernel
def t118477 : CertTree := (.advance 5 7 t158107)
theorem t118477_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,5,11,0,4,6] [] [] t118477 = true := by
  dsimp only [t118477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158107_ok]
  decide +kernel
def t118476 : CertTree := (.conflictDup 2 4 4 7)
theorem t118476_ok : checkTreeNode 12 85 12 [1,2,11,9,8,7,5,0,0,4,6] [] [] t118476 = true := by
  decide +kernel
def t118475 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118475_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,5,0,0,4,6] [11] [] t118475 = true := by
  decide +kernel
def t118474 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118474_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,11,9,4,6] [] [] t118474 = true := by
  decide +kernel
def t118473 : CertTree := (.conflictDup 3 5 8 11)
theorem t118473_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,5,0,9,4,6] [] [] t118473 = true := by
  decide +kernel
def t118472 : CertTree := (.conflictDup 2 4 8 11)
theorem t118472_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,5,0,9,4,6] [] [] t118472 = true := by
  decide +kernel
def t118471 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118471_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,0,9,4,6] [11] [] t118471 = true := by
  decide +kernel
def t118470 : CertTree := (.conflictDup 5 8 8 11)
theorem t118470_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,9,11,4,6] [] [] t118470 = true := by
  decide +kernel
def t118469 : CertTree := (.advance 5 7 t158106)
theorem t118469_ok : checkTreeNode 12 85 12 [1,2,0,8,11,7,5,9,0,4,6] [] [] t118469 = true := by
  dsimp only [t118469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158106_ok]
  decide +kernel
def t118468 : CertTree := (.conflictDup 0 3 6 8)
theorem t118468_ok : checkTreeNode 12 85 12 [1,2,11,8,0,7,5,9,0,4,6] [] [] t118468 = true := by
  decide +kernel
def t118467 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118467_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,5,9,0,4,6] [11] [] t118467 = true := by
  decide +kernel
def t118466 : CertTree := (.conflictDup 4 7 8 11)
theorem t118466_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,5,0,11,4,6] [] [] t118466 = true := by
  decide +kernel
def t118465 : CertTree := (.conflictDup 4 6 6 8)
theorem t118465_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,5,11,0,4,6] [] [] t118465 = true := by
  decide +kernel
def t118464 : CertTree := (.conflictDup 1 4 4 7)
theorem t118464_ok : checkTreeNode 12 85 12 [1,2,11,8,9,7,5,0,0,4,6] [] [] t118464 = true := by
  decide +kernel
def t118463 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118463_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,5,0,0,4,6] [11] [] t118463 = true := by
  decide +kernel
def t118462 : CertTree := (.conflictDup 4 6 6 8)
theorem t118462_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,5,11,8,4,6] [] [] t118462 = true := by
  decide +kernel
def t118461 : CertTree := (.conflictDup 3 5 8 11)
theorem t118461_ok : checkTreeNode 12 85 12 [1,2,0,11,7,9,5,0,8,4,6] [] [] t118461 = true := by
  decide +kernel
def t118460 : CertTree := (.conflictDup 0 3 5 7)
theorem t118460_ok : checkTreeNode 12 85 12 [1,2,11,0,7,9,5,0,8,4,6] [] [] t118460 = true := by
  decide +kernel
def t118459 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t118459_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,5,0,8,4,6] [11] [] t118459 = true := by
  decide +kernel
def t118458 : CertTree := (.conflictDup 3 5 6 8)
theorem t118458_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,5,11,8,4,6] [] [] t118458 = true := by
  decide +kernel
def t118457 : CertTree := (.conflictDup 4 6 8 11)
theorem t118457_ok : checkTreeNode 12 85 12 [1,2,0,9,7,11,5,0,8,4,6] [] [] t118457 = true := by
  decide +kernel
def t118456 : CertTree := (.dual 4 [(1,p 0x1321071e398a),(1,p 0x4210)] [])
theorem t118456_ok : checkTreeNode 12 85 12 [1,2,11,9,7,0,5,0,8,4,6] [] [] t118456 = true := by
  decide +kernel
def t118455 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118455_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,5,0,8,4,6] [11] [] t118455 = true := by
  decide +kernel
def t118454 : CertTree := (.conflictDup 4 7 8 11)
theorem t118454_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,5,8,11,4,6] [] [] t118454 = true := by
  decide +kernel
def t118453 : CertTree := (.branch false t158103 [(2,t158104),(8,t158105)])
theorem t118453_ok : checkTreeNode 12 85 12 [1,2,0,11,7,9,5,8,0,4,6] [] [] t118453 = true := by
  dsimp only [t118453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158103_ok,t158104_ok,t158105_ok]
  decide +kernel
def t118452 : CertTree := (.conflictDup 1 3 6 8)
theorem t118452_ok : checkTreeNode 12 85 12 [1,2,11,0,7,9,5,8,0,4,6] [] [] t118452 = true := by
  decide +kernel
def t118451 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118451_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,5,8,0,4,6] [11] [] t118451 = true := by
  decide +kernel
def t118450 : CertTree := (.conflictDup 4 6 8 10)
theorem t118450_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,5,9,11,4,6] [] [] t118450 = true := by
  decide +kernel
def t118449 : CertTree := (.branch false t158100 [(2,t158101),(8,t158102)])
theorem t118449_ok : checkTreeNode 12 85 12 [1,2,0,11,7,8,5,9,0,4,6] [] [] t118449 = true := by
  dsimp only [t118449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158100_ok,t158101_ok,t158102_ok]
  decide +kernel
def t118448 : CertTree := (.conflictDup 0 3 6 8)
theorem t118448_ok : checkTreeNode 12 85 12 [1,2,11,0,7,8,5,9,0,4,6] [] [] t118448 = true := by
  decide +kernel
def t118447 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t118447_ok : checkTreeNode 12 85 12 [1,2,0,0,7,8,5,9,0,4,6] [11] [] t118447 = true := by
  decide +kernel
def t118446 : CertTree := (.conflictDup 4 6 8 10)
theorem t118446_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,5,0,11,4,6] [] [] t118446 = true := by
  decide +kernel
def t118445 : CertTree := (.conflictDup 3 5 6 8)
theorem t118445_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,5,11,0,4,6] [] [] t118445 = true := by
  decide +kernel
def t118444 : CertTree := (.conflictDup 1 3 5 7)
theorem t118444_ok : checkTreeNode 12 85 12 [1,2,11,9,7,8,5,0,0,4,6] [] [] t118444 = true := by
  decide +kernel
def t118443 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118443_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,5,0,0,4,6] [11] [] t118443 = true := by
  decide +kernel
def t118442 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t118442_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,5,11,9,4,6] [] [] t118442 = true := by
  decide +kernel
def t118441 : CertTree := (.branch false t158097 [(2,t158098),(7,t158099)])
theorem t118441_ok : checkTreeNode 12 85 12 [1,2,0,8,7,11,5,0,9,4,6] [] [] t118441 = true := by
  dsimp only [t118441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158097_ok,t158098_ok,t158099_ok]
  decide +kernel
def t118440 : CertTree := (.conflictDup 2 4 8 11)
theorem t118440_ok : checkTreeNode 12 85 12 [1,2,11,8,7,0,5,0,9,4,6] [] [] t118440 = true := by
  decide +kernel
def t118439 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118439_ok : checkTreeNode 12 85 12 [1,2,0,8,7,0,5,0,9,4,6] [11] [] t118439 = true := by
  decide +kernel
def t118438 : CertTree := (.conflictDup 4 7 8 11)
theorem t118438_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,5,0,11,4,6] [] [] t118438 = true := by
  decide +kernel
def t118437 : CertTree := (.conflictDup 4 6 6 8)
theorem t118437_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,5,11,0,4,6] [] [] t118437 = true := by
  decide +kernel
def t118436 : CertTree := (.conflictDup 0 3 5 7)
theorem t118436_ok : checkTreeNode 12 85 12 [1,2,11,8,7,9,5,0,0,4,6] [] [] t118436 = true := by
  decide +kernel
def t118435 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118435_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,5,0,0,4,6] [11] [] t118435 = true := by
  decide +kernel
def t118434 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118434_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,5,11,8,4,6] [] [] t118434 = true := by
  decide +kernel
def t118433 : CertTree := (.conflictDup 3 5 8 11)
theorem t118433_ok : checkTreeNode 12 85 12 [1,2,0,7,11,9,5,0,8,4,6] [] [] t118433 = true := by
  decide +kernel
def t118432 : CertTree := (.conflictDup 2 4 8 11)
theorem t118432_ok : checkTreeNode 12 85 12 [1,2,11,7,0,9,5,0,8,4,6] [] [] t118432 = true := by
  decide +kernel
def t118431 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t118431_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,5,0,8,4,6] [11] [] t118431 = true := by
  decide +kernel
def t118430 : CertTree := (.conflictDup 3 5 6 8)
theorem t118430_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,5,11,8,4,6] [] [] t118430 = true := by
  decide +kernel
def t118429 : CertTree := (.conflictDup 3 5 5 7)
theorem t118429_ok : checkTreeNode 12 85 12 [1,2,0,7,9,11,5,0,8,4,6] [] [] t118429 = true := by
  decide +kernel
def t118428 : CertTree := (.conflictDup 2 4 8 11)
theorem t118428_ok : checkTreeNode 12 85 12 [1,2,11,7,9,0,5,0,8,4,6] [] [] t118428 = true := by
  decide +kernel
def t118427 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118427_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,5,0,8,4,6] [11] [] t118427 = true := by
  decide +kernel
def t118426 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118426_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,5,8,11,4,6] [] [] t118426 = true := by
  decide +kernel
def t118425 : CertTree := (.branch false t158094 [(2,t158095),(8,t158096)])
theorem t118425_ok : checkTreeNode 12 85 12 [1,2,0,7,11,9,5,8,0,4,6] [] [] t118425 = true := by
  dsimp only [t118425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158094_ok,t158095_ok,t158096_ok]
  decide +kernel
def t118424 : CertTree := (.conflictDup 1 3 6 8)
theorem t118424_ok : checkTreeNode 12 85 12 [1,2,11,7,0,9,5,8,0,4,6] [] [] t118424 = true := by
  decide +kernel
def t118423 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118423_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,5,8,0,4,6] [11] [] t118423 = true := by
  decide +kernel
def t118422 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t118422_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,5,9,11,4,6] [] [] t118422 = true := by
  decide +kernel
def t118421 : CertTree := (.branch false t158091 [(2,t158092),(8,t158093)])
theorem t118421_ok : checkTreeNode 12 85 12 [1,2,0,7,11,8,5,9,0,4,6] [] [] t118421 = true := by
  dsimp only [t118421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158091_ok,t158092_ok,t158093_ok]
  decide +kernel
def t118420 : CertTree := (.conflictDup 0 3 6 8)
theorem t118420_ok : checkTreeNode 12 85 12 [1,2,11,7,0,8,5,9,0,4,6] [] [] t118420 = true := by
  decide +kernel
def t118419 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t118419_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,5,9,0,4,6] [11] [] t118419 = true := by
  decide +kernel
def t118418 : CertTree := (.branch false t158088 [(2,t158089),(7,t158090)])
theorem t118418_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,5,0,11,4,6] [] [] t118418 = true := by
  dsimp only [t118418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158088_ok,t158089_ok,t158090_ok]
  decide +kernel
def t118417 : CertTree := (.conflictDup 3 5 6 8)
theorem t118417_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,5,11,0,4,6] [] [] t118417 = true := by
  decide +kernel
def t118416 : CertTree := (.conflictDup 1 3 5 7)
theorem t118416_ok : checkTreeNode 12 85 12 [1,2,11,7,9,8,5,0,0,4,6] [] [] t118416 = true := by
  decide +kernel
def t118415 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118415_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,5,0,0,4,6] [11] [] t118415 = true := by
  decide +kernel
def t118414 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t118414_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,5,11,9,4,6] [] [] t118414 = true := by
  decide +kernel
def t118413 : CertTree := (.conflictDup 4 6 8 11)
theorem t118413_ok : checkTreeNode 12 85 12 [1,2,0,7,8,11,5,0,9,4,6] [] [] t118413 = true := by
  decide +kernel
def t118412 : CertTree := (.conflictDup 1 3 8 10)
theorem t118412_ok : checkTreeNode 12 85 12 [1,2,11,7,8,0,5,0,9,4,6] [] [] t118412 = true := by
  decide +kernel
def t118411 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t118411_ok : checkTreeNode 12 85 12 [1,2,0,7,8,0,5,0,9,4,6] [11] [] t118411 = true := by
  decide +kernel
def t118410 : CertTree := (.conflictDup 3 5 8 10)
theorem t118410_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,5,0,11,4,6] [] [] t118410 = true := by
  decide +kernel
def t118409 : CertTree := (.branch false t158085 [(2,t158086),(8,t158087)])
theorem t118409_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,5,11,0,4,6] [] [] t118409 = true := by
  dsimp only [t118409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158085_ok,t158086_ok,t158087_ok]
  decide +kernel
def t118408 : CertTree := (.conflictDup 0 3 5 7)
theorem t118408_ok : checkTreeNode 12 85 12 [1,2,11,7,8,9,5,0,0,4,6] [] [] t118408 = true := by
  decide +kernel
def t118407 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t118407_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,5,0,0,4,6] [11] [] t118407 = true := by
  decide +kernel
def t80826 : CertTree := (.advance 8 10 t118512)
theorem t80826_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,5,0,7,4,6] [] [] t80826 = true := by
  dsimp only [t80826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118512_ok]
  decide +kernel
def t80825 : CertTree := (.advance 8 10 t118511)
theorem t80825_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,0,7,4,6] [] [] t80825 = true := by
  dsimp only [t80825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118511_ok]
  decide +kernel
def t80824 : CertTree := (.branch false t118507 [(2,t118508),(3,t118509),(8,t118510)])
theorem t80824_ok : checkTreeNode 12 85 11 [1,2,0,0,9,8,5,7,0,4,6] [] [] t80824 = true := by
  dsimp only [t80824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118507_ok,t118508_ok,t118509_ok,t118510_ok]
  decide +kernel
def t80823 : CertTree := (.branch false t118503 [(2,t118504),(4,t118505),(8,t118506)])
theorem t80823_ok : checkTreeNode 12 85 11 [1,2,0,9,0,8,5,7,0,4,6] [] [] t80823 = true := by
  dsimp only [t80823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118503_ok,t118504_ok,t118505_ok,t118506_ok]
  decide +kernel
def t80822 : CertTree := (.branch false t118499 [(2,t118500),(3,t118501),(8,t118502)])
theorem t80822_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,5,7,0,4,6] [] [] t80822 = true := by
  dsimp only [t80822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118499_ok,t118500_ok,t118501_ok,t118502_ok]
  decide +kernel
def t80821 : CertTree := (.branch false t118495 [(2,t118496),(4,t118497),(8,t118498)])
theorem t80821_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,5,7,0,4,6] [] [] t80821 = true := by
  dsimp only [t80821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118495_ok,t118496_ok,t118497_ok,t118498_ok]
  decide +kernel
def t80820 : CertTree := (.branch false t118491 [(2,t118492),(3,t118493),(8,t118494)])
theorem t80820_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,5,8,0,4,6] [] [] t80820 = true := by
  dsimp only [t80820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118491_ok,t118492_ok,t118493_ok,t118494_ok]
  decide +kernel
def t80819 : CertTree := (.branch false t118487 [(2,t118488),(4,t118489),(8,t118490)])
theorem t80819_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,5,8,0,4,6] [] [] t80819 = true := by
  dsimp only [t80819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118487_ok,t118488_ok,t118489_ok,t118490_ok]
  decide +kernel
def t80818 : CertTree := (.branch false t118483 [(2,t118484),(3,t118485),(7,t118486)])
theorem t80818_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,5,0,9,4,6] [] [] t80818 = true := by
  dsimp only [t80818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118483_ok,t118484_ok,t118485_ok,t118486_ok]
  decide +kernel
def t80817 : CertTree := (.branch false t118479 [(2,t118480),(3,t118481),(8,t118482)])
theorem t80817_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,5,9,0,4,6] [] [] t80817 = true := by
  dsimp only [t80817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118479_ok,t118480_ok,t118481_ok,t118482_ok]
  decide +kernel
def t80816 : CertTree := (.branch false t118475 [(2,t118476),(7,t118477),(8,t118478)])
theorem t80816_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,5,0,0,4,6] [] [] t80816 = true := by
  dsimp only [t80816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118475_ok,t118476_ok,t118477_ok,t118478_ok]
  decide +kernel
def t80815 : CertTree := (.branch false t118471 [(2,t118472),(4,t118473),(7,t118474)])
theorem t80815_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,0,9,4,6] [] [] t80815 = true := by
  dsimp only [t80815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118471_ok,t118472_ok,t118473_ok,t118474_ok]
  decide +kernel
def t80814 : CertTree := (.branch false t118467 [(2,t118468),(4,t118469),(8,t118470)])
theorem t80814_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,9,0,4,6] [] [] t80814 = true := by
  dsimp only [t80814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118467_ok,t118468_ok,t118469_ok,t118470_ok]
  decide +kernel
def t80813 : CertTree := (.branch false t118463 [(2,t118464),(7,t118465),(8,t118466)])
theorem t80813_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,5,0,0,4,6] [] [] t80813 = true := by
  dsimp only [t80813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118463_ok,t118464_ok,t118465_ok,t118466_ok]
  decide +kernel
def t80812 : CertTree := (.branch false t118459 [(2,t118460),(3,t118461),(7,t118462)])
theorem t80812_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,5,0,8,4,6] [] [] t80812 = true := by
  dsimp only [t80812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118459_ok,t118460_ok,t118461_ok,t118462_ok]
  decide +kernel
def t80811 : CertTree := (.branch false t118455 [(2,t118456),(5,t118457),(7,t118458)])
theorem t80811_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,5,0,8,4,6] [] [] t80811 = true := by
  dsimp only [t80811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118455_ok,t118456_ok,t118457_ok,t118458_ok]
  decide +kernel
def t80810 : CertTree := (.branch false t118451 [(2,t118452),(3,t118453),(8,t118454)])
theorem t80810_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,5,8,0,4,6] [] [] t80810 = true := by
  dsimp only [t80810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118451_ok,t118452_ok,t118453_ok,t118454_ok]
  decide +kernel
def t80809 : CertTree := (.branch false t118447 [(2,t118448),(3,t118449),(8,t118450)])
theorem t80809_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,5,9,0,4,6] [] [] t80809 = true := by
  dsimp only [t80809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118447_ok,t118448_ok,t118449_ok,t118450_ok]
  decide +kernel
def t80808 : CertTree := (.branch false t118443 [(2,t118444),(7,t118445),(8,t118446)])
theorem t80808_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,5,0,0,4,6] [] [] t80808 = true := by
  dsimp only [t80808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118443_ok,t118444_ok,t118445_ok,t118446_ok]
  decide +kernel
def t80807 : CertTree := (.branch false t118439 [(2,t118440),(5,t118441),(7,t118442)])
theorem t80807_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,5,0,9,4,6] [] [] t80807 = true := by
  dsimp only [t80807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118439_ok,t118440_ok,t118441_ok,t118442_ok]
  decide +kernel
def t80806 : CertTree := (.branch false t118435 [(2,t118436),(7,t118437),(8,t118438)])
theorem t80806_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,5,0,0,4,6] [] [] t80806 = true := by
  dsimp only [t80806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118435_ok,t118436_ok,t118437_ok,t118438_ok]
  decide +kernel
def t80805 : CertTree := (.branch false t118431 [(2,t118432),(4,t118433),(7,t118434)])
theorem t80805_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,5,0,8,4,6] [] [] t80805 = true := by
  dsimp only [t80805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118431_ok,t118432_ok,t118433_ok,t118434_ok]
  decide +kernel
def t80804 : CertTree := (.branch false t118427 [(2,t118428),(5,t118429),(7,t118430)])
theorem t80804_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,5,0,8,4,6] [] [] t80804 = true := by
  dsimp only [t80804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118427_ok,t118428_ok,t118429_ok,t118430_ok]
  decide +kernel
def t80803 : CertTree := (.branch false t118423 [(2,t118424),(4,t118425),(8,t118426)])
theorem t80803_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,5,8,0,4,6] [] [] t80803 = true := by
  dsimp only [t80803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118423_ok,t118424_ok,t118425_ok,t118426_ok]
  decide +kernel
def t80802 : CertTree := (.branch false t118419 [(2,t118420),(4,t118421),(8,t118422)])
theorem t80802_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,5,9,0,4,6] [] [] t80802 = true := by
  dsimp only [t80802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118419_ok,t118420_ok,t118421_ok,t118422_ok]
  decide +kernel
def t80801 : CertTree := (.branch false t118415 [(2,t118416),(7,t118417),(8,t118418)])
theorem t80801_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,5,0,0,4,6] [] [] t80801 = true := by
  dsimp only [t80801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118415_ok,t118416_ok,t118417_ok,t118418_ok]
  decide +kernel
def t80800 : CertTree := (.branch false t118411 [(2,t118412),(5,t118413),(7,t118414)])
theorem t80800_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,5,0,9,4,6] [] [] t80800 = true := by
  dsimp only [t80800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118411_ok,t118412_ok,t118413_ok,t118414_ok]
  decide +kernel
def t80799 : CertTree := (.branch false t118407 [(2,t118408),(7,t118409),(8,t118410)])
theorem t80799_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,5,0,0,4,6] [] [] t80799 = true := by
  dsimp only [t80799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118407_ok,t118408_ok,t118409_ok,t118410_ok]
  decide +kernel
def t45282 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t45282_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,9,7,4,6] [] [] t45282 = true := by
  decide +kernel
def t45281 : CertTree := (.conflictDup 4 6 8 11)
theorem t45281_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,5,0,7,4,6] [] [] t45281 = true := by
  decide +kernel
def t45280 : CertTree := (.advance 9 11 t80826)
theorem t45280_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,5,0,7,4,6] [] [] t45280 = true := by
  dsimp only [t45280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80826_ok]
  decide +kernel
def t45279 : CertTree := (.conflictDup 1 3 8 10)
theorem t45279_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,5,0,7,4,6] [] [] t45279 = true := by
  decide +kernel
def t45278 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t45278_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,0,7,4,6] [9] [] t45278 = true := by
  decide +kernel
def t45277 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45277_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,9,7,4,6] [] [] t45277 = true := by
  decide +kernel
def t45276 : CertTree := (.conflictDup 4 6 8 11)
theorem t45276_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,0,7,4,6] [] [] t45276 = true := by
  decide +kernel
def t45275 : CertTree := (.conflictDup 3 5 8 11)
theorem t45275_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,0,7,4,6] [] [] t45275 = true := by
  decide +kernel
def t45274 : CertTree := (.conflictDup 1 3 8 10)
theorem t45274_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,0,7,4,6] [] [] t45274 = true := by
  decide +kernel
def t45273 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t45273_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,0,7,4,6] [9] [] t45273 = true := by
  decide +kernel
def t45272 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45272_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,9,7,4,6] [] [] t45272 = true := by
  decide +kernel
def t45271 : CertTree := (.advance 9 11 t80825)
theorem t45271_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,0,7,4,6] [] [] t45271 = true := by
  dsimp only [t45271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80825_ok]
  decide +kernel
def t45270 : CertTree := (.conflictDup 3 5 8 11)
theorem t45270_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,0,7,4,6] [] [] t45270 = true := by
  decide +kernel
def t45269 : CertTree := (.conflictDup 2 4 8 11)
theorem t45269_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,0,7,4,6] [] [] t45269 = true := by
  decide +kernel
def t45268 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45268_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,0,7,4,6] [9] [] t45268 = true := by
  decide +kernel
def t45267 : CertTree := (.conflictDup 5 7 8 10)
theorem t45267_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,7,9,4,6] [] [] t45267 = true := by
  decide +kernel
def t45266 : CertTree := (.advance 9 11 t80824)
theorem t45266_ok : checkTreeNode 12 85 10 [1,2,0,0,9,8,5,7,0,4,6] [] [] t45266 = true := by
  dsimp only [t45266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80824_ok]
  decide +kernel
def t45265 : CertTree := (.advance 9 11 t80823)
theorem t45265_ok : checkTreeNode 12 85 10 [1,2,0,9,0,8,5,7,0,4,6] [] [] t45265 = true := by
  dsimp only [t45265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80823_ok]
  decide +kernel
def t45264 : CertTree := (.conflictDup 0 3 6 8)
theorem t45264_ok : checkTreeNode 12 85 10 [1,2,9,0,0,8,5,7,0,4,6] [] [] t45264 = true := by
  decide +kernel
def t45263 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45263_ok : checkTreeNode 12 85 10 [1,2,0,0,0,8,5,7,0,4,6] [9] [] t45263 = true := by
  decide +kernel
def t45262 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45262_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,7,9,4,6] [] [] t45262 = true := by
  decide +kernel
def t45261 : CertTree := (.advance 9 11 t80822)
theorem t45261_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,5,7,0,4,6] [] [] t45261 = true := by
  dsimp only [t45261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80822_ok]
  decide +kernel
def t45260 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45260_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,5,7,0,4,6] [] [] t45260 = true := by
  decide +kernel
def t45259 : CertTree := (.conflictDup 0 3 6 8)
theorem t45259_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,5,7,0,4,6] [] [] t45259 = true := by
  decide +kernel
def t45258 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45258_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,5,7,0,4,6] [9] [] t45258 = true := by
  decide +kernel
def t45257 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45257_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,7,9,4,6] [] [] t45257 = true := by
  decide +kernel
def t45256 : CertTree := (.advance 9 11 t80821)
theorem t45256_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,5,7,0,4,6] [] [] t45256 = true := by
  dsimp only [t45256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80821_ok]
  decide +kernel
def t45255 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45255_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,5,7,0,4,6] [] [] t45255 = true := by
  decide +kernel
def t45254 : CertTree := (.conflictDup 0 3 6 8)
theorem t45254_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,5,7,0,4,6] [] [] t45254 = true := by
  decide +kernel
def t45253 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45253_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,5,7,0,4,6] [9] [] t45253 = true := by
  decide +kernel
def t45252 : CertTree := (.conflictDup 6 8 8 10)
theorem t45252_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,5,8,9,4,6] [] [] t45252 = true := by
  decide +kernel
def t45251 : CertTree := (.advance 9 11 t80820)
theorem t45251_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,5,8,0,4,6] [] [] t45251 = true := by
  dsimp only [t45251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80820_ok]
  decide +kernel
def t45250 : CertTree := (.advance 9 11 t80819)
theorem t45250_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,5,8,0,4,6] [] [] t45250 = true := by
  dsimp only [t45250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80819_ok]
  decide +kernel
def t45249 : CertTree := (.conflictDup 0 3 5 7)
theorem t45249_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,5,8,0,4,6] [] [] t45249 = true := by
  decide +kernel
def t45248 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t45248_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,5,8,0,4,6] [9] [] t45248 = true := by
  decide +kernel
def t45247 : CertTree := (.advance 9 11 t80818)
theorem t45247_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,9,4,6] [] [] t45247 = true := by
  dsimp only [t45247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80818_ok]
  decide +kernel
def t45246 : CertTree := (.advance 9 11 t80817)
theorem t45246_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,9,0,4,6] [] [] t45246 = true := by
  dsimp only [t45246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80817_ok]
  decide +kernel
def t45245 : CertTree := (.advance 9 11 t80816)
theorem t45245_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,5,0,0,4,6] [] [] t45245 = true := by
  dsimp only [t45245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80816_ok]
  decide +kernel
def t45244 : CertTree := (.conflictDup 0 3 5 7)
theorem t45244_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,5,0,0,4,6] [] [] t45244 = true := by
  decide +kernel
def t45243 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45243_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,5,0,0,4,6] [9] [] t45243 = true := by
  decide +kernel
def t45242 : CertTree := (.advance 9 11 t80815)
theorem t45242_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,0,9,4,6] [] [] t45242 = true := by
  dsimp only [t45242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80815_ok]
  decide +kernel
def t45241 : CertTree := (.advance 9 11 t80814)
theorem t45241_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,9,0,4,6] [] [] t45241 = true := by
  dsimp only [t45241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80814_ok]
  decide +kernel
def t45240 : CertTree := (.advance 9 11 t80813)
theorem t45240_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,5,0,0,4,6] [] [] t45240 = true := by
  dsimp only [t45240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80813_ok]
  decide +kernel
def t45239 : CertTree := (.conflictDup 0 3 5 7)
theorem t45239_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,5,0,0,4,6] [] [] t45239 = true := by
  decide +kernel
def t45238 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45238_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,0,0,4,6] [9] [] t45238 = true := by
  decide +kernel
def t45237 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45237_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,9,8,4,6] [] [] t45237 = true := by
  decide +kernel
def t45236 : CertTree := (.advance 9 11 t80812)
theorem t45236_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,0,8,4,6] [] [] t45236 = true := by
  dsimp only [t45236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80812_ok]
  decide +kernel
def t45235 : CertTree := (.advance 9 11 t80811)
theorem t45235_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,0,8,4,6] [] [] t45235 = true := by
  dsimp only [t45235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80811_ok]
  decide +kernel
def t45234 : CertTree := (.conflictDup 0 3 8 10)
theorem t45234_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,0,8,4,6] [] [] t45234 = true := by
  decide +kernel
def t45233 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t45233_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,0,8,4,6] [9] [] t45233 = true := by
  decide +kernel
def t45232 : CertTree := (.conflictDup 6 8 8 10)
theorem t45232_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,8,9,4,6] [] [] t45232 = true := by
  decide +kernel
def t45231 : CertTree := (.advance 9 11 t80810)
theorem t45231_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,8,0,4,6] [] [] t45231 = true := by
  dsimp only [t45231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80810_ok]
  decide +kernel
def t45230 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45230_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,8,0,4,6] [] [] t45230 = true := by
  decide +kernel
def t45229 : CertTree := (.dual 1 [(1,p 0x1294863182108)] [])
theorem t45229_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,8,0,4,6] [] [] t45229 = true := by
  decide +kernel
def t45228 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t45228_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,8,0,4,6] [9] [] t45228 = true := by
  decide +kernel
def t45227 : CertTree := (.conflictDup 5 7 8 10)
theorem t45227_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,9,4,6] [] [] t45227 = true := by
  decide +kernel
def t45226 : CertTree := (.advance 9 11 t80809)
theorem t45226_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,9,0,4,6] [] [] t45226 = true := by
  dsimp only [t45226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80809_ok]
  decide +kernel
def t45225 : CertTree := (.advance 9 11 t80808)
theorem t45225_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,5,0,0,4,6] [] [] t45225 = true := by
  dsimp only [t45225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80808_ok]
  decide +kernel
def t45224 : CertTree := (.dual 10000 [(3333,p 0x1744841c2908),(3334,p 0x84202108)] [])
theorem t45224_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,5,0,0,4,6] [] [] t45224 = true := by
  decide +kernel
def t45223 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t45223_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,5,0,0,4,6] [9] [] t45223 = true := by
  decide +kernel
def t45222 : CertTree := (.advance 9 11 t80807)
theorem t45222_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,0,9,4,6] [] [] t45222 = true := by
  dsimp only [t45222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80807_ok]
  decide +kernel
def t45221 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45221_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,9,0,4,6] [] [] t45221 = true := by
  decide +kernel
def t45220 : CertTree := (.advance 9 11 t80806)
theorem t45220_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,5,0,0,4,6] [] [] t45220 = true := by
  dsimp only [t45220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80806_ok]
  decide +kernel
def t45219 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t45219_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,5,0,0,4,6] [] [] t45219 = true := by
  decide +kernel
def t45218 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45218_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,5,0,0,4,6] [9] [] t45218 = true := by
  decide +kernel
def t45217 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45217_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,9,8,4,6] [] [] t45217 = true := by
  decide +kernel
def t45216 : CertTree := (.advance 9 11 t80805)
theorem t45216_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,5,0,8,4,6] [] [] t45216 = true := by
  dsimp only [t45216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80805_ok]
  decide +kernel
def t45215 : CertTree := (.advance 9 11 t80804)
theorem t45215_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,5,0,8,4,6] [] [] t45215 = true := by
  dsimp only [t45215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80804_ok]
  decide +kernel
def t45214 : CertTree := (.conflictDup 1 4 8 11)
theorem t45214_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,5,0,8,4,6] [] [] t45214 = true := by
  decide +kernel
def t45213 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t45213_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,0,8,4,6] [9] [] t45213 = true := by
  decide +kernel
def t45212 : CertTree := (.conflictDup 6 8 8 10)
theorem t45212_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,8,9,4,6] [] [] t45212 = true := by
  decide +kernel
def t45211 : CertTree := (.advance 9 11 t80803)
theorem t45211_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,5,8,0,4,6] [] [] t45211 = true := by
  dsimp only [t45211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80803_ok]
  decide +kernel
def t45210 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45210_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,5,8,0,4,6] [] [] t45210 = true := by
  decide +kernel
def t45209 : CertTree := (.dual 10002 [(55,p 0x5cb4a05a4e4d11ca40c51862883142),(164,p 0x5cb4a05a4e4d11ca40c51852882942),(54,p 0x5cb4a04a4e45118a40c51852882942),(765,p 0x172d281293913c62902946),(55,p 0xb9494113c62902946),(492,p 0xb4a479a2948),(328,p 0x25291e294a),(218,p 0x1a294a)] [])
theorem t45209_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,5,8,0,4,6] [] [] t45209 = true := by
  decide +kernel
def t45208 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t45208_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,8,0,4,6] [9] [] t45208 = true := by
  decide +kernel
def t45207 : CertTree := (.conflictDup 5 7 8 10)
theorem t45207_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,0,9,4,6] [] [] t45207 = true := by
  decide +kernel
def t45206 : CertTree := (.advance 9 11 t80802)
theorem t45206_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,9,0,4,6] [] [] t45206 = true := by
  dsimp only [t45206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80802_ok]
  decide +kernel
def t45205 : CertTree := (.advance 9 11 t80801)
theorem t45205_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,5,0,0,4,6] [] [] t45205 = true := by
  dsimp only [t45205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80801_ok]
  decide +kernel
def t45204 : CertTree := (.dual 10003 [(93,p 0xbae4a0e2506223148),(1388,p 0xba6420e21061e3148),(834,p 0x2e9908388418394a),(278,p 0x264210)] [])
theorem t45204_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,5,0,0,4,6] [] [] t45204 = true := by
  decide +kernel
def t45203 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45203_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,0,0,4,6] [9] [] t45203 = true := by
  decide +kernel
def t45202 : CertTree := (.advance 9 11 t80800)
theorem t45202_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,0,9,4,6] [] [] t45202 = true := by
  dsimp only [t45202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80800_ok]
  decide +kernel
def t45201 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45201_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,9,0,4,6] [] [] t45201 = true := by
  decide +kernel
def t45200 : CertTree := (.advance 9 11 t80799)
theorem t45200_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,5,0,0,4,6] [] [] t45200 = true := by
  dsimp only [t45200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80799_ok]
  decide +kernel
def t45199 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t45199_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,5,0,0,4,6] [] [] t45199 = true := by
  decide +kernel
def t45198 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45198_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,5,0,0,4,6] [9] [] t45198 = true := by
  decide +kernel
def t22940 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t22940_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,8,7,4,6] [] [] t22940 = true := by
  decide +kernel
def t22939 : CertTree := (.branch false t45278 [(2,t45279),(3,t45280),(4,t45281),(7,t45282)])
theorem t22939_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,0,7,4,6] [] [] t22939 = true := by
  dsimp only [t22939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45278_ok,t45279_ok,t45280_ok,t45281_ok,t45282_ok]
  decide +kernel
def t22938 : CertTree := (.branch false t45273 [(2,t45274),(3,t45275),(5,t45276),(7,t45277)])
theorem t22938_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,0,7,4,6] [] [] t22938 = true := by
  dsimp only [t22938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45273_ok,t45274_ok,t45275_ok,t45276_ok,t45277_ok]
  decide +kernel
def t22937 : CertTree := (.branch false t45268 [(2,t45269),(4,t45270),(5,t45271),(7,t45272)])
theorem t22937_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,0,7,4,6] [] [] t22937 = true := by
  dsimp only [t22937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45268_ok,t45269_ok,t45270_ok,t45271_ok,t45272_ok]
  decide +kernel
def t22936 : CertTree := (.conflictDup 1 3 9 11)
theorem t22936_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,0,7,4,6] [] [] t22936 = true := by
  decide +kernel
def t22935 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t22935_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,0,7,4,6] [8] [] t22935 = true := by
  decide +kernel
def t22934 : CertTree := (.conflictDup 6 8 8 10)
theorem t22934_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,7,8,4,6] [] [] t22934 = true := by
  decide +kernel
def t22933 : CertTree := (.branch false t45263 [(2,t45264),(3,t45265),(4,t45266),(8,t45267)])
theorem t22933_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,5,7,0,4,6] [] [] t22933 = true := by
  dsimp only [t22933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45263_ok,t45264_ok,t45265_ok,t45266_ok,t45267_ok]
  decide +kernel
def t22932 : CertTree := (.branch false t45258 [(2,t45259),(3,t45260),(5,t45261),(8,t45262)])
theorem t22932_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,5,7,0,4,6] [] [] t22932 = true := by
  dsimp only [t22932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45258_ok,t45259_ok,t45260_ok,t45261_ok,t45262_ok]
  decide +kernel
def t22931 : CertTree := (.branch false t45253 [(2,t45254),(4,t45255),(5,t45256),(8,t45257)])
theorem t22931_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,5,7,0,4,6] [] [] t22931 = true := by
  dsimp only [t22931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45253_ok,t45254_ok,t45255_ok,t45256_ok,t45257_ok]
  decide +kernel
def t22930 : CertTree := (.conflictDup 1 3 9 11)
theorem t22930_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,5,7,0,4,6] [] [] t22930 = true := by
  decide +kernel
def t22929 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t22929_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,5,7,0,4,6] [8] [] t22929 = true := by
  decide +kernel
def t22928 : CertTree := (.conflictDup 5 7 8 10)
theorem t22928_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,8,4,6] [] [] t22928 = true := by
  decide +kernel
def t22927 : CertTree := (.branch false t45248 [(2,t45249),(3,t45250),(4,t45251),(8,t45252)])
theorem t22927_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,8,0,4,6] [] [] t22927 = true := by
  dsimp only [t22927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45248_ok,t45249_ok,t45250_ok,t45251_ok,t45252_ok]
  decide +kernel
def t22926 : CertTree := (.branch false t45243 [(2,t45244),(3,t45245),(7,t45246),(8,t45247)])
theorem t22926_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,5,0,0,4,6] [] [] t22926 = true := by
  dsimp only [t22926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45243_ok,t45244_ok,t45245_ok,t45246_ok,t45247_ok]
  decide +kernel
def t22925 : CertTree := (.branch false t45238 [(2,t45239),(4,t45240),(7,t45241),(8,t45242)])
theorem t22925_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,5,0,0,4,6] [] [] t22925 = true := by
  dsimp only [t22925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45238_ok,t45239_ok,t45240_ok,t45241_ok,t45242_ok]
  decide +kernel
def t22924 : CertTree := (.conflictDup 1 3 9 11)
theorem t22924_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,5,0,0,4,6] [] [] t22924 = true := by
  decide +kernel
def t22923 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t22923_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,0,0,4,6] [8] [] t22923 = true := by
  decide +kernel
def t22922 : CertTree := (.branch false t45233 [(2,t45234),(3,t45235),(5,t45236),(7,t45237)])
theorem t22922_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,8,4,6] [] [] t22922 = true := by
  dsimp only [t22922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45233_ok,t45234_ok,t45235_ok,t45236_ok,t45237_ok]
  decide +kernel
def t22921 : CertTree := (.branch false t45228 [(2,t45229),(3,t45230),(5,t45231),(8,t45232)])
theorem t22921_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,8,0,4,6] [] [] t22921 = true := by
  dsimp only [t22921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45228_ok,t45229_ok,t45230_ok,t45231_ok,t45232_ok]
  decide +kernel
def t22920 : CertTree := (.branch false t45223 [(2,t45224),(3,t45225),(7,t45226),(8,t45227)])
theorem t22920_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,5,0,0,4,6] [] [] t22920 = true := by
  dsimp only [t22920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45223_ok,t45224_ok,t45225_ok,t45226_ok,t45227_ok]
  decide +kernel
def t22919 : CertTree := (.branch false t45218 [(2,t45219),(5,t45220),(7,t45221),(8,t45222)])
theorem t22919_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,5,0,0,4,6] [] [] t22919 = true := by
  dsimp only [t22919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45218_ok,t45219_ok,t45220_ok,t45221_ok,t45222_ok]
  decide +kernel
def t22918 : CertTree := (.conflictDup 1 3 9 11)
theorem t22918_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,5,0,0,4,6] [] [] t22918 = true := by
  decide +kernel
def t22917 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t22917_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,0,0,4,6] [8] [] t22917 = true := by
  decide +kernel
def t22916 : CertTree := (.branch false t45213 [(2,t45214),(4,t45215),(5,t45216),(7,t45217)])
theorem t22916_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,0,8,4,6] [] [] t22916 = true := by
  dsimp only [t22916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45213_ok,t45214_ok,t45215_ok,t45216_ok,t45217_ok]
  decide +kernel
def t22915 : CertTree := (.branch false t45208 [(2,t45209),(4,t45210),(5,t45211),(8,t45212)])
theorem t22915_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,8,0,4,6] [] [] t22915 = true := by
  dsimp only [t22915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45208_ok,t45209_ok,t45210_ok,t45211_ok,t45212_ok]
  decide +kernel
def t22914 : CertTree := (.branch false t45203 [(2,t45204),(4,t45205),(7,t45206),(8,t45207)])
theorem t22914_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,5,0,0,4,6] [] [] t22914 = true := by
  dsimp only [t22914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45203_ok,t45204_ok,t45205_ok,t45206_ok,t45207_ok]
  decide +kernel
def t22913 : CertTree := (.branch false t45198 [(2,t45199),(5,t45200),(7,t45201),(8,t45202)])
theorem t22913_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,5,0,0,4,6] [] [] t22913 = true := by
  dsimp only [t22913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45198_ok,t45199_ok,t45200_ok,t45201_ok,t45202_ok]
  decide +kernel
def t22912 : CertTree := (.conflictDup 1 3 9 11)
theorem t22912_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,5,0,0,4,6] [] [] t22912 = true := by
  decide +kernel
def t22911 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t22911_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,0,0,4,6] [8] [] t22911 = true := by
  decide +kernel
def t11126 : CertTree := (.branch false t22935 [(2,t22936),(3,t22937),(4,t22938),(5,t22939),(7,t22940)])
theorem t11126_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,7,4,6] [] [] t11126 = true := by
  dsimp only [t11126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22935_ok,t22936_ok,t22937_ok,t22938_ok,t22939_ok,t22940_ok]
  decide +kernel
def t11125 : CertTree := (.branch false t22929 [(2,t22930),(3,t22931),(4,t22932),(5,t22933),(8,t22934)])
theorem t11125_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,7,0,4,6] [] [] t11125 = true := by
  dsimp only [t11125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22929_ok,t22930_ok,t22931_ok,t22932_ok,t22933_ok,t22934_ok]
  decide +kernel
def t11124 : CertTree := (.branch false t22923 [(2,t22924),(3,t22925),(4,t22926),(7,t22927),(8,t22928)])
theorem t11124_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,0,0,4,6] [] [] t11124 = true := by
  dsimp only [t11124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22923_ok,t22924_ok,t22925_ok,t22926_ok,t22927_ok,t22928_ok]
  decide +kernel
def t11123 : CertTree := (.branch false t22917 [(2,t22918),(3,t22919),(5,t22920),(7,t22921),(8,t22922)])
theorem t11123_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,0,0,4,6] [] [] t11123 = true := by
  dsimp only [t11123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22917_ok,t22918_ok,t22919_ok,t22920_ok,t22921_ok,t22922_ok]
  decide +kernel
def t11122 : CertTree := (.branch false t22911 [(2,t22912),(4,t22913),(5,t22914),(7,t22915),(8,t22916)])
theorem t11122_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,0,0,4,6] [] [] t11122 = true := by
  dsimp only [t11122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22911_ok,t22912_ok,t22913_ok,t22914_ok,t22915_ok,t22916_ok]
  decide +kernel
def t11121 : CertTree := (.conflictDup 0 3 9 11)
theorem t11121_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,0,0,4,6] [] [] t11121 = true := by
  decide +kernel
def t11120 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t11120_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,0,0,4,6] [7] [] t11120 = true := by
  decide +kernel
def t4526 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a9a239482c518828c2),(1,p 0xb96b5172d282689e31482c418820c2),(1,p 0xb5ac318c)] [])
theorem t4526_ok : checkTreeNode 12 85 7 [1,2,0,6,0,0,0,5,0,4,0] [] [] t4526 = true := by
  decide +kernel
def t4525 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a8a268a41852082902),(417,p 0xb96b5172d282a8a268841842082102),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t4525_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,5,0,4,0] [] [] t4525 = true := by
  decide +kernel
def t4524 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t4524_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,5,0,4,0] [6] [] t4524 = true := by
  decide +kernel
def t4523 : CertTree := (.branch false t11120 [(2,t11121),(3,t11122),(4,t11123),(5,t11124),(7,t11125),(8,t11126)])
theorem t4523_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,0,0,4,6] [] [] t4523 = true := by
  dsimp only [t4523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11120_ok,t11121_ok,t11122_ok,t11123_ok,t11124_ok,t11125_ok,t11126_ok]
  decide +kernel
end Pure12L85
