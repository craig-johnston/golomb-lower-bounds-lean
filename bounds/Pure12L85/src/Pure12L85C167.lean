import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202073 : CertTree := (.conflictDup 3 5 5 7)
theorem t202073_ok : checkTreeNode 12 85 15 [1,8,0,2,14,5,11,12,6,4,3] [] [] t202073 = true := by
  decide +kernel
def t202072 : CertTree := (.conflictDup 0 4 7 11)
theorem t202072_ok : checkTreeNode 12 85 15 [1,8,14,2,0,5,11,12,6,4,3] [] [] t202072 = true := by
  decide +kernel
def t202071 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t202071_ok : checkTreeNode 12 85 15 [1,8,0,2,0,5,11,12,6,4,3] [14] [] t202071 = true := by
  decide +kernel
def t187819 : CertTree := (.branch false t202071 [(2,t202072),(4,t202073)])
theorem t187819_ok : checkTreeNode 12 85 14 [1,8,0,2,0,5,11,12,6,4,3] [] [] t187819 = true := by
  dsimp only [t187819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202071_ok,t202072_ok,t202073_ok]
  decide +kernel
def t187818 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t187818_ok : checkTreeNode 12 85 14 [1,9,0,2,0,5,6,13,8,4,3] [] [] t187818 = true := by
  decide +kernel
def t187817 : CertTree := (.conflictDup 3 5 8 11)
theorem t187817_ok : checkTreeNode 12 85 14 [1,9,0,2,13,5,6,0,8,4,3] [] [] t187817 = true := by
  decide +kernel
def t187816 : CertTree := (.conflictDup 2 4 8 11)
theorem t187816_ok : checkTreeNode 12 85 14 [1,9,13,2,0,5,6,0,8,4,3] [] [] t187816 = true := by
  decide +kernel
def t187815 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t187815_ok : checkTreeNode 12 85 14 [1,9,0,2,0,5,6,0,8,4,3] [13] [] t187815 = true := by
  decide +kernel
def t187814 : CertTree := (.conflictDup 3 7 7 10)
theorem t187814_ok : checkTreeNode 12 85 14 [1,8,0,2,13,5,6,12,10,4,3] [] [] t187814 = true := by
  decide +kernel
def t187813 : CertTree := (.conflictDup 0 3 7 9)
theorem t187813_ok : checkTreeNode 12 85 14 [1,8,13,2,0,5,6,12,10,4,3] [] [] t187813 = true := by
  decide +kernel
def t187812 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187812_ok : checkTreeNode 12 85 14 [1,8,0,2,0,5,6,12,10,4,3] [13] [] t187812 = true := by
  decide +kernel
def t187811 : CertTree := (.conflictDup 3 6 8 10)
theorem t187811_ok : checkTreeNode 12 85 14 [1,8,0,2,10,5,6,0,13,4,3] [] [] t187811 = true := by
  decide +kernel
def t187810 : CertTree := (.dual 14 [(1,p 0x172d2816938b4984a4a3c718830c2)] [])
theorem t187810_ok : checkTreeNode 12 85 14 [1,8,0,2,10,5,6,13,0,4,3] [] [] t187810 = true := by
  decide +kernel
def t187809 : CertTree := (.conflictDup 1 3 4 7)
theorem t187809_ok : checkTreeNode 12 85 14 [1,8,13,2,10,5,6,0,0,4,3] [] [] t187809 = true := by
  decide +kernel
def t187808 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t187808_ok : checkTreeNode 12 85 14 [1,8,0,2,10,5,6,0,0,4,3] [13] [] t187808 = true := by
  decide +kernel
def t187807 : CertTree := (.conflictDup 1 4 8 11)
theorem t187807_ok : checkTreeNode 12 85 14 [1,8,10,2,0,5,6,0,13,4,3] [] [] t187807 = true := by
  decide +kernel
def t187806 : CertTree := (.conflictDup 0 3 6 8)
theorem t187806_ok : checkTreeNode 12 85 14 [1,8,10,2,0,5,6,13,0,4,3] [] [] t187806 = true := by
  decide +kernel
def t187805 : CertTree := (.conflictDup 1 3 4 6)
theorem t187805_ok : checkTreeNode 12 85 14 [1,8,10,2,13,5,6,0,0,4,3] [] [] t187805 = true := by
  decide +kernel
def t187804 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t187804_ok : checkTreeNode 12 85 14 [1,8,10,2,0,5,6,0,0,4,3] [13] [] t187804 = true := by
  decide +kernel
def t160446 : CertTree := (.conflictDup 5 7 7 9)
theorem t160446_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,12,11,6,4,3] [] [] t160446 = true := by
  decide +kernel
def t160445 : CertTree := (.conflictDup 4 6 7 9)
theorem t160445_ok : checkTreeNode 12 85 13 [1,8,0,2,12,5,0,11,6,4,3] [] [] t160445 = true := by
  decide +kernel
def t160444 : CertTree := (.conflictDup 0 3 7 10)
theorem t160444_ok : checkTreeNode 12 85 13 [1,8,12,2,0,5,0,11,6,4,3] [] [] t160444 = true := by
  decide +kernel
def t160443 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t160443_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,0,11,6,4,3] [12] [] t160443 = true := by
  decide +kernel
def t160442 : CertTree := (.advance 8 11 t187819)
theorem t160442_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,11,12,6,4,3] [] [] t160442 = true := by
  dsimp only [t160442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187819_ok]
  decide +kernel
def t160441 : CertTree := (.dual 2 [(1,p 0x942020c6)] [])
theorem t160441_ok : checkTreeNode 12 85 13 [1,8,0,2,12,5,11,0,6,4,3] [] [] t160441 = true := by
  decide +kernel
def t160440 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t160440_ok : checkTreeNode 12 85 13 [1,8,12,2,0,5,11,0,6,4,3] [] [] t160440 = true := by
  decide +kernel
def t160439 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160439_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,11,0,6,4,3] [12] [] t160439 = true := by
  decide +kernel
def t160438 : CertTree := (.branch false t187815 [(2,t187816),(4,t187817),(7,t187818)])
theorem t160438_ok : checkTreeNode 12 85 13 [1,9,0,2,0,5,6,0,8,4,3] [] [] t160438 = true := by
  dsimp only [t160438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187815_ok,t187816_ok,t187817_ok,t187818_ok]
  decide +kernel
def t160437 : CertTree := (.conflictDup 5 8 8 11)
theorem t160437_ok : checkTreeNode 12 85 13 [1,9,0,2,0,5,6,8,12,4,3] [] [] t160437 = true := by
  decide +kernel
def t160436 : CertTree := (.conflictDup 3 5 6 8)
theorem t160436_ok : checkTreeNode 12 85 13 [1,9,0,2,12,5,6,8,0,4,3] [] [] t160436 = true := by
  decide +kernel
def t160435 : CertTree := (.conflictDup 2 4 6 8)
theorem t160435_ok : checkTreeNode 12 85 13 [1,9,12,2,0,5,6,8,0,4,3] [] [] t160435 = true := by
  decide +kernel
def t160434 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160434_ok : checkTreeNode 12 85 13 [1,9,0,2,0,5,6,8,0,4,3] [12] [] t160434 = true := by
  decide +kernel
def t160433 : CertTree := (.branch false t187812 [(2,t187813),(4,t187814)])
theorem t160433_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,12,10,4,3] [] [] t160433 = true := by
  dsimp only [t160433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187812_ok,t187813_ok,t187814_ok]
  decide +kernel
def t160432 : CertTree := (.conflictDup 4 6 8 11)
theorem t160432_ok : checkTreeNode 12 85 13 [1,8,0,2,12,5,6,0,10,4,3] [] [] t160432 = true := by
  decide +kernel
def t160431 : CertTree := (.conflictDup 2 4 8 10)
theorem t160431_ok : checkTreeNode 12 85 13 [1,8,12,2,0,5,6,0,10,4,3] [] [] t160431 = true := by
  decide +kernel
def t160430 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t160430_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,0,10,4,3] [12] [] t160430 = true := by
  decide +kernel
def t160429 : CertTree := (.conflictDup 6 8 8 10)
theorem t160429_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,10,12,4,3] [] [] t160429 = true := by
  decide +kernel
def t160428 : CertTree := (.dual 9998 [(556,p 0xb96940b49c5a4c3c618830c2),(277,p 0xb96940b49c5a4c34518828c2)] [])
theorem t160428_ok : checkTreeNode 12 85 13 [1,8,0,2,12,5,6,10,0,4,3] [] [] t160428 = true := by
  decide +kernel
def t160427 : CertTree := (.conflictDup 0 3 5 8)
theorem t160427_ok : checkTreeNode 12 85 13 [1,8,12,2,0,5,6,10,0,4,3] [] [] t160427 = true := by
  decide +kernel
def t160426 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t160426_ok : checkTreeNode 12 85 13 [1,8,0,2,0,5,6,10,0,4,3] [12] [] t160426 = true := by
  decide +kernel
def t160425 : CertTree := (.branch false t187808 [(2,t187809),(7,t187810),(8,t187811)])
theorem t160425_ok : checkTreeNode 12 85 13 [1,8,0,2,10,5,6,0,0,4,3] [] [] t160425 = true := by
  dsimp only [t160425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187808_ok,t187809_ok,t187810_ok,t187811_ok]
  decide +kernel
def t160424 : CertTree := (.branch false t187804 [(4,t187805),(7,t187806),(8,t187807)])
theorem t160424_ok : checkTreeNode 12 85 13 [1,8,10,2,0,5,6,0,0,4,3] [] [] t160424 = true := by
  dsimp only [t160424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187804_ok,t187805_ok,t187806_ok,t187807_ok]
  decide +kernel
def t122113 : CertTree := (.branch false t160443 [(2,t160444),(4,t160445),(6,t160446)])
theorem t122113_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,0,11,6,4,3] [] [] t122113 = true := by
  dsimp only [t122113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160443_ok,t160444_ok,t160445_ok,t160446_ok]
  decide +kernel
def t122112 : CertTree := (.branch false t160439 [(2,t160440),(4,t160441),(7,t160442)])
theorem t122112_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,11,0,6,4,3] [] [] t122112 = true := by
  dsimp only [t122112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160439_ok,t160440_ok,t160441_ok,t160442_ok]
  decide +kernel
def t122111 : CertTree := (.conflictDup 3 5 8 11)
theorem t122111_ok : checkTreeNode 12 85 12 [1,8,0,2,11,5,0,0,6,4,3] [] [] t122111 = true := by
  decide +kernel
def t122110 : CertTree := (.conflictDup 2 4 8 11)
theorem t122110_ok : checkTreeNode 12 85 12 [1,8,11,2,0,5,0,0,6,4,3] [] [] t122110 = true := by
  decide +kernel
def t122109 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t122109_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,0,0,6,4,3] [11] [] t122109 = true := by
  decide +kernel
def t122108 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t122108_ok : checkTreeNode 12 85 12 [1,9,0,2,0,5,8,6,11,4,3] [] [] t122108 = true := by
  decide +kernel
def t122107 : CertTree := (.conflictDup 3 5 5 7)
theorem t122107_ok : checkTreeNode 12 85 12 [1,9,0,2,11,5,8,6,0,4,3] [] [] t122107 = true := by
  decide +kernel
def t122106 : CertTree := (.conflictDup 2 4 5 7)
theorem t122106_ok : checkTreeNode 12 85 12 [1,9,11,2,0,5,8,6,0,4,3] [] [] t122106 = true := by
  decide +kernel
def t122105 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122105_ok : checkTreeNode 12 85 12 [1,9,0,2,0,5,8,6,0,4,3] [11] [] t122105 = true := by
  decide +kernel
def t122104 : CertTree := (.conflictDup 6 8 8 10)
theorem t122104_ok : checkTreeNode 12 85 12 [1,0,8,2,0,5,9,6,11,4,3] [] [] t122104 = true := by
  decide +kernel
def t122103 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t122103_ok : checkTreeNode 12 85 12 [1,0,8,2,11,5,9,6,0,4,3] [] [] t122103 = true := by
  decide +kernel
def t122102 : CertTree := (.conflictDup 0 3 5 8)
theorem t122102_ok : checkTreeNode 12 85 12 [1,11,8,2,0,5,9,6,0,4,3] [] [] t122102 = true := by
  decide +kernel
def t122101 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t122101_ok : checkTreeNode 12 85 12 [1,0,8,2,0,5,9,6,0,4,3] [11] [] t122101 = true := by
  decide +kernel
def t122100 : CertTree := (.conflictDup 6 8 8 11)
theorem t122100_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,11,6,10,4,3] [] [] t122100 = true := by
  decide +kernel
def t122099 : CertTree := (.conflictDup 4 6 7 9)
theorem t122099_ok : checkTreeNode 12 85 12 [1,8,0,2,11,5,0,6,10,4,3] [] [] t122099 = true := by
  decide +kernel
def t122098 : CertTree := (.conflictDup 0 3 7 10)
theorem t122098_ok : checkTreeNode 12 85 12 [1,8,11,2,0,5,0,6,10,4,3] [] [] t122098 = true := by
  decide +kernel
def t122097 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t122097_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,0,6,10,4,3] [11] [] t122097 = true := by
  decide +kernel
def t122096 : CertTree := (.conflictDup 5 7 8 10)
theorem t122096_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,10,6,11,4,3] [] [] t122096 = true := by
  decide +kernel
def t122095 : CertTree := (.conflictDup 4 6 6 8)
theorem t122095_ok : checkTreeNode 12 85 12 [1,8,0,2,11,5,10,6,0,4,3] [] [] t122095 = true := by
  decide +kernel
def t122094 : CertTree := (.conflictDup 1 4 5 8)
theorem t122094_ok : checkTreeNode 12 85 12 [1,8,11,2,0,5,10,6,0,4,3] [] [] t122094 = true := by
  decide +kernel
def t122093 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t122093_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,10,6,0,4,3] [11] [] t122093 = true := by
  decide +kernel
def t122092 : CertTree := (.conflictDup 4 6 8 10)
theorem t122092_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,0,6,11,4,3] [] [] t122092 = true := by
  decide +kernel
def t122091 : CertTree := (.conflictDup 3 6 6 8)
theorem t122091_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,11,6,0,4,3] [] [] t122091 = true := by
  decide +kernel
def t122090 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122090_ok : checkTreeNode 12 85 12 [1,8,11,2,10,5,0,6,0,4,3] [] [] t122090 = true := by
  decide +kernel
def t122089 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t122089_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,0,6,0,4,3] [11] [] t122089 = true := by
  decide +kernel
def t122088 : CertTree := (.advance 8 10 t160438)
theorem t122088_ok : checkTreeNode 12 85 12 [1,9,0,2,0,5,6,0,8,4,3] [] [] t122088 = true := by
  dsimp only [t122088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160438_ok]
  decide +kernel
def t122087 : CertTree := (.branch false t160434 [(2,t160435),(4,t160436),(8,t160437)])
theorem t122087_ok : checkTreeNode 12 85 12 [1,9,0,2,0,5,6,8,0,4,3] [] [] t122087 = true := by
  dsimp only [t122087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160434_ok,t160435_ok,t160436_ok,t160437_ok]
  decide +kernel
def t122086 : CertTree := (.branch false t160430 [(2,t160431),(4,t160432),(7,t160433)])
theorem t122086_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,6,0,10,4,3] [] [] t122086 = true := by
  dsimp only [t122086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160430_ok,t160431_ok,t160432_ok,t160433_ok]
  decide +kernel
def t122085 : CertTree := (.branch false t160426 [(2,t160427),(4,t160428),(8,t160429)])
theorem t122085_ok : checkTreeNode 12 85 12 [1,8,0,2,0,5,6,10,0,4,3] [] [] t122085 = true := by
  dsimp only [t122085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160426_ok,t160427_ok,t160428_ok,t160429_ok]
  decide +kernel
def t122084 : CertTree := (.advance 3 5 t160425)
theorem t122084_ok : checkTreeNode 12 85 12 [1,8,0,2,10,5,6,0,0,4,3] [] [] t122084 = true := by
  dsimp only [t122084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160425_ok]
  decide +kernel
def t122083 : CertTree := (.advance 2 4 t160424)
theorem t122083_ok : checkTreeNode 12 85 12 [1,8,10,2,0,5,6,0,0,4,3] [] [] t122083 = true := by
  dsimp only [t122083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160424_ok]
  decide +kernel
def t85095 : CertTree := (.branch false t122109 [(2,t122110),(4,t122111),(6,t122112),(7,t122113)])
theorem t85095_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,0,0,6,4,3] [] [] t85095 = true := by
  dsimp only [t85095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122109_ok,t122110_ok,t122111_ok,t122112_ok,t122113_ok]
  decide +kernel
def t85094 : CertTree := (.conflictDup 6 8 8 10)
theorem t85094_ok : checkTreeNode 12 85 11 [1,0,9,2,0,5,8,6,10,4,3] [] [] t85094 = true := by
  decide +kernel
def t85093 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t85093_ok : checkTreeNode 12 85 11 [1,0,9,2,10,5,8,6,0,4,3] [] [] t85093 = true := by
  decide +kernel
def t85092 : CertTree := (.conflictDup 1 3 5 8)
theorem t85092_ok : checkTreeNode 12 85 11 [1,10,9,2,0,5,8,6,0,4,3] [] [] t85092 = true := by
  decide +kernel
def t85091 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t85091_ok : checkTreeNode 12 85 11 [1,0,9,2,0,5,8,6,0,4,3] [10] [] t85091 = true := by
  decide +kernel
def t85090 : CertTree := (.branch false t122105 [(2,t122106),(4,t122107),(8,t122108)])
theorem t85090_ok : checkTreeNode 12 85 11 [1,9,0,2,0,5,8,6,0,4,3] [] [] t85090 = true := by
  dsimp only [t85090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122105_ok,t122106_ok,t122107_ok,t122108_ok]
  decide +kernel
def t85089 : CertTree := (.branch false t122101 [(1,t122102),(4,t122103),(8,t122104)])
theorem t85089_ok : checkTreeNode 12 85 11 [1,0,8,2,0,5,9,6,0,4,3] [] [] t85089 = true := by
  dsimp only [t85089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122101_ok,t122102_ok,t122103_ok,t122104_ok]
  decide +kernel
def t85088 : CertTree := (.branch false t122097 [(2,t122098),(4,t122099),(6,t122100)])
theorem t85088_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,0,6,10,4,3] [] [] t85088 = true := by
  dsimp only [t85088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122097_ok,t122098_ok,t122099_ok,t122100_ok]
  decide +kernel
def t85087 : CertTree := (.branch false t122093 [(2,t122094),(4,t122095),(8,t122096)])
theorem t85087_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,10,6,0,4,3] [] [] t85087 = true := by
  dsimp only [t85087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122093_ok,t122094_ok,t122095_ok,t122096_ok]
  decide +kernel
def t85086 : CertTree := (.branch false t122089 [(2,t122090),(6,t122091),(8,t122092)])
theorem t85086_ok : checkTreeNode 12 85 11 [1,8,0,2,10,5,0,6,0,4,3] [] [] t85086 = true := by
  dsimp only [t85086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122089_ok,t122090_ok,t122091_ok,t122092_ok]
  decide +kernel
def t85085 : CertTree := (.dual 5 [(1,p 0x1729282241cc3462902946)] [])
theorem t85085_ok : checkTreeNode 12 85 11 [1,8,10,2,0,5,0,6,0,4,3] [] [] t85085 = true := by
  decide +kernel
def t85084 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t85084_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,0,6,0,4,3] [10] [] t85084 = true := by
  decide +kernel
def t85083 : CertTree := (.advance 5 7 t122088)
theorem t85083_ok : checkTreeNode 12 85 11 [1,9,0,2,0,5,6,0,8,4,3] [] [] t85083 = true := by
  dsimp only [t85083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122088_ok]
  decide +kernel
def t85082 : CertTree := (.advance 5 7 t122087)
theorem t85082_ok : checkTreeNode 12 85 11 [1,9,0,2,0,5,6,8,0,4,3] [] [] t85082 = true := by
  dsimp only [t85082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122087_ok]
  decide +kernel
def t85081 : CertTree := (.advance 5 7 t122086)
theorem t85081_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,6,0,10,4,3] [] [] t85081 = true := by
  dsimp only [t85081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122086_ok]
  decide +kernel
def t85080 : CertTree := (.advance 5 7 t122085)
theorem t85080_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,6,10,0,4,3] [] [] t85080 = true := by
  dsimp only [t85080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122085_ok]
  decide +kernel
def t85079 : CertTree := (.advance 5 7 t122084)
theorem t85079_ok : checkTreeNode 12 85 11 [1,8,0,2,10,5,6,0,0,4,3] [] [] t85079 = true := by
  dsimp only [t85079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122084_ok]
  decide +kernel
def t85078 : CertTree := (.advance 5 7 t122083)
theorem t85078_ok : checkTreeNode 12 85 11 [1,8,10,2,0,5,6,0,0,4,3] [] [] t85078 = true := by
  dsimp only [t85078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122083_ok]
  decide +kernel
def t85077 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t85077_ok : checkTreeNode 12 85 11 [1,8,0,2,0,5,6,0,0,4,3] [10] [] t85077 = true := by
  decide +kernel
def t49097 : CertTree := (.advance 8 10 t85095)
theorem t49097_ok : checkTreeNode 12 85 10 [1,8,0,2,0,5,0,0,6,4,3] [] [] t49097 = true := by
  dsimp only [t49097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85095_ok]
  decide +kernel
def t49096 : CertTree := (.conflictDup 5 7 8 10)
theorem t49096_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,8,6,9,4,3] [] [] t49096 = true := by
  decide +kernel
def t49095 : CertTree := (.conflictDup 4 6 6 8)
theorem t49095_ok : checkTreeNode 12 85 10 [1,0,0,2,9,5,8,6,0,4,3] [] [] t49095 = true := by
  decide +kernel
def t49094 : CertTree := (.branch false t85091 [(1,t85092),(4,t85093),(8,t85094)])
theorem t49094_ok : checkTreeNode 12 85 10 [1,0,9,2,0,5,8,6,0,4,3] [] [] t49094 = true := by
  dsimp only [t49094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85091_ok,t85092_ok,t85093_ok,t85094_ok]
  decide +kernel
def t49093 : CertTree := (.advance 0 2 t85090)
theorem t49093_ok : checkTreeNode 12 85 10 [1,9,0,2,0,5,8,6,0,4,3] [] [] t49093 = true := by
  dsimp only [t49093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85090_ok]
  decide +kernel
def t49092 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t49092_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,8,6,0,4,3] [9] [] t49092 = true := by
  decide +kernel
def t49091 : CertTree := (.conflictDup 4 6 8 10)
theorem t49091_ok : checkTreeNode 12 85 10 [1,0,0,2,8,5,0,6,9,4,3] [] [] t49091 = true := by
  decide +kernel
def t49090 : CertTree := (.conflictDup 3 6 6 8)
theorem t49090_ok : checkTreeNode 12 85 10 [1,0,0,2,8,5,9,6,0,4,3] [] [] t49090 = true := by
  decide +kernel
def t49089 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49089_ok : checkTreeNode 12 85 10 [1,0,9,2,8,5,0,6,0,4,3] [] [] t49089 = true := by
  decide +kernel
def t49088 : CertTree := (.conflictDup 0 2 3 5)
theorem t49088_ok : checkTreeNode 12 85 10 [1,9,0,2,8,5,0,6,0,4,3] [] [] t49088 = true := by
  decide +kernel
def t49087 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t49087_ok : checkTreeNode 12 85 10 [1,0,0,2,8,5,0,6,0,4,3] [9] [] t49087 = true := by
  decide +kernel
def t49086 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t49086_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,0,6,9,4,3] [] [] t49086 = true := by
  decide +kernel
def t49085 : CertTree := (.advance 2 4 t85089)
theorem t49085_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,9,6,0,4,3] [] [] t49085 = true := by
  dsimp only [t49085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85089_ok]
  decide +kernel
def t49084 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t49084_ok : checkTreeNode 12 85 10 [1,0,8,2,9,5,0,6,0,4,3] [] [] t49084 = true := by
  decide +kernel
def t49083 : CertTree := (.conflictDup 0 2 2 4)
theorem t49083_ok : checkTreeNode 12 85 10 [1,9,8,2,0,5,0,6,0,4,3] [] [] t49083 = true := by
  decide +kernel
def t49082 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t49082_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,0,6,0,4,3] [9] [] t49082 = true := by
  decide +kernel
def t49081 : CertTree := (.branch false t85084 [(2,t85085),(4,t85086),(6,t85087),(8,t85088)])
theorem t49081_ok : checkTreeNode 12 85 10 [1,8,0,2,0,5,0,6,0,4,3] [] [] t49081 = true := by
  dsimp only [t49081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85084_ok,t85085_ok,t85086_ok,t85087_ok,t85088_ok]
  decide +kernel
def t49080 : CertTree := (.conflictDup 6 8 8 11)
theorem t49080_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,6,9,8,4,3] [] [] t49080 = true := by
  decide +kernel
def t49079 : CertTree := (.conflictDup 3 5 5 7)
theorem t49079_ok : checkTreeNode 12 85 10 [1,0,0,2,9,5,6,0,8,4,3] [] [] t49079 = true := by
  decide +kernel
def t49078 : CertTree := (.conflictDup 2 4 5 7)
theorem t49078_ok : checkTreeNode 12 85 10 [1,0,9,2,0,5,6,0,8,4,3] [] [] t49078 = true := by
  decide +kernel
def t49077 : CertTree := (.advance 0 2 t85083)
theorem t49077_ok : checkTreeNode 12 85 10 [1,9,0,2,0,5,6,0,8,4,3] [] [] t49077 = true := by
  dsimp only [t49077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85083_ok]
  decide +kernel
def t49076 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t49076_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,6,0,8,4,3] [9] [] t49076 = true := by
  decide +kernel
def t49075 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t49075_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,6,8,9,4,3] [] [] t49075 = true := by
  decide +kernel
def t49074 : CertTree := (.conflictDup 4 6 6 8)
theorem t49074_ok : checkTreeNode 12 85 10 [1,0,0,2,9,5,6,8,0,4,3] [] [] t49074 = true := by
  decide +kernel
def t49073 : CertTree := (.conflictDup 2 4 5 7)
theorem t49073_ok : checkTreeNode 12 85 10 [1,0,9,2,0,5,6,8,0,4,3] [] [] t49073 = true := by
  decide +kernel
def t49072 : CertTree := (.advance 0 2 t85082)
theorem t49072_ok : checkTreeNode 12 85 10 [1,9,0,2,0,5,6,8,0,4,3] [] [] t49072 = true := by
  dsimp only [t49072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85082_ok]
  decide +kernel
def t49071 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c4472906962882),(1,p 0x5cb4a04a4e3c62905922082),(2,p 0x2e5a503c62904922082),(3,p 0x5a5234529038e1882),(1,p 0x14a50a1082)] [])
theorem t49071_ok : checkTreeNode 12 85 10 [1,0,0,2,0,5,6,8,0,4,3] [9] [] t49071 = true := by
  decide +kernel
def t49070 : CertTree := (.dual 8 [(1,p 0x2e520e21061e394818a3122082),(1,p 0xa1082)] [])
theorem t49070_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,6,0,9,4,3] [] [] t49070 = true := by
  decide +kernel
def t49069 : CertTree := (.dual 10000 [(638,p 0x5cb4a05a4e2d262241481ca3162882),(213,p 0x5cb4a05a4e29261e394818a3122082),(1809,p 0xa1082)] [])
theorem t49069_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,6,9,0,4,3] [] [] t49069 = true := by
  decide +kernel
def t49068 : CertTree := (.conflictDup 3 5 5 7)
theorem t49068_ok : checkTreeNode 12 85 10 [1,0,8,2,9,5,6,0,0,4,3] [] [] t49068 = true := by
  decide +kernel
def t49067 : CertTree := (.conflictDup 0 2 2 4)
theorem t49067_ok : checkTreeNode 12 85 10 [1,9,8,2,0,5,6,0,0,4,3] [] [] t49067 = true := by
  decide +kernel
def t49066 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t49066_ok : checkTreeNode 12 85 10 [1,0,8,2,0,5,6,0,0,4,3] [9] [] t49066 = true := by
  decide +kernel
def t49065 : CertTree := (.branch false t85077 [(2,t85078),(4,t85079),(7,t85080),(8,t85081)])
theorem t49065_ok : checkTreeNode 12 85 10 [1,8,0,2,0,5,6,0,0,4,3] [] [] t49065 = true := by
  dsimp only [t49065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85077_ok,t85078_ok,t85079_ok,t85080_ok,t85081_ok]
  decide +kernel
def t25245 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t25245_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,8,6,4,3] [] [] t25245 = true := by
  decide +kernel
def t25244 : CertTree := (.conflictDup 5 7 8 11)
theorem t25244_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,8,0,6,4,3] [] [] t25244 = true := by
  decide +kernel
def t25243 : CertTree := (.conflictDup 4 6 8 11)
theorem t25243_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,0,0,6,4,3] [] [] t25243 = true := by
  decide +kernel
def t25242 : CertTree := (.conflictDup 2 4 8 10)
theorem t25242_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,0,0,6,4,3] [] [] t25242 = true := by
  decide +kernel
def t25241 : CertTree := (.advance 0 2 t49097)
theorem t25241_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,0,0,6,4,3] [] [] t25241 = true := by
  dsimp only [t25241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49097_ok]
  decide +kernel
def t25240 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t25240_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,0,6,4,3] [8] [] t25240 = true := by
  decide +kernel
def t25239 : CertTree := (.dual 40 [(1,p 0x2a49cc3c62905922082),(3,p 0x2641cc3c62905922082),(1,p 0x2641cc3462904922082),(3,p 0x2239cc34629048a1082)] [])
theorem t25239_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,6,8,4,3] [] [] t25239 = true := by
  decide +kernel
def t25238 : CertTree := (.branch false t49092 [(1,t49093),(2,t49094),(4,t49095),(8,t49096)])
theorem t25238_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,8,6,0,4,3] [] [] t25238 = true := by
  dsimp only [t25238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49092_ok,t49093_ok,t49094_ok,t49095_ok,t49096_ok]
  decide +kernel
def t25237 : CertTree := (.branch false t49087 [(1,t49088),(2,t49089),(6,t49090),(8,t49091)])
theorem t25237_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,0,6,0,4,3] [] [] t25237 = true := by
  dsimp only [t25237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49087_ok,t49088_ok,t49089_ok,t49090_ok,t49091_ok]
  decide +kernel
def t25236 : CertTree := (.branch false t49082 [(1,t49083),(4,t49084),(6,t49085),(8,t49086)])
theorem t25236_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,0,6,0,4,3] [] [] t25236 = true := by
  dsimp only [t25236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49082_ok,t49083_ok,t49084_ok,t49085_ok,t49086_ok]
  decide +kernel
def t25235 : CertTree := (.advance 0 2 t49081)
theorem t25235_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,0,6,0,4,3] [] [] t25235 = true := by
  dsimp only [t25235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49081_ok]
  decide +kernel
def t25234 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25234_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,0,6,0,4,3] [8] [] t25234 = true := by
  decide +kernel
def t25233 : CertTree := (.branch false t49076 [(1,t49077),(2,t49078),(4,t49079),(7,t49080)])
theorem t25233_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,6,0,8,4,3] [] [] t25233 = true := by
  dsimp only [t25233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49076_ok,t49077_ok,t49078_ok,t49079_ok,t49080_ok]
  decide +kernel
def t25232 : CertTree := (.branch false t49071 [(1,t49072),(2,t49073),(4,t49074),(8,t49075)])
theorem t25232_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,6,8,0,4,3] [] [] t25232 = true := by
  dsimp only [t25232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49071_ok,t49072_ok,t49073_ok,t49074_ok,t49075_ok]
  decide +kernel
def t25231 : CertTree := (.dual 4998 [(104,p 0xbae5a0e2d0616828b41079e3882),(1042,p 0x1744841c48a1082),(677,p 0x842048a1082),(156,p 0x21080a1082)] [])
theorem t25231_ok : checkTreeNode 12 85 9 [1,0,0,2,8,5,6,0,0,4,3] [] [] t25231 = true := by
  decide +kernel
def t25230 : CertTree := (.branch false t49066 [(1,t49067),(4,t49068),(7,t49069),(8,t49070)])
theorem t25230_ok : checkTreeNode 12 85 9 [1,0,8,2,0,5,6,0,0,4,3] [] [] t25230 = true := by
  dsimp only [t25230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49066_ok,t49067_ok,t49068_ok,t49069_ok,t49070_ok]
  decide +kernel
def t25229 : CertTree := (.advance 0 2 t49065)
theorem t25229_ok : checkTreeNode 12 85 9 [1,8,0,2,0,5,6,0,0,4,3] [] [] t25229 = true := by
  dsimp only [t25229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49065_ok]
  decide +kernel
def t25228 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t25228_ok : checkTreeNode 12 85 9 [1,0,0,2,0,5,6,0,0,4,3] [8] [] t25228 = true := by
  decide +kernel
def t12335 : CertTree := (.branch false t25240 [(1,t25241),(2,t25242),(4,t25243),(6,t25244),(7,t25245)])
theorem t12335_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,0,6,4,3] [] [] t12335 = true := by
  dsimp only [t12335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25240_ok,t25241_ok,t25242_ok,t25243_ok,t25244_ok,t25245_ok]
  decide +kernel
def t12334 : CertTree := (.branch false t25234 [(1,t25235),(2,t25236),(4,t25237),(6,t25238),(8,t25239)])
theorem t12334_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,0,6,0,4,3] [] [] t12334 = true := by
  dsimp only [t12334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25234_ok,t25235_ok,t25236_ok,t25237_ok,t25238_ok,t25239_ok]
  decide +kernel
def t12333 : CertTree := (.branch false t25228 [(1,t25229),(2,t25230),(4,t25231),(7,t25232),(8,t25233)])
theorem t12333_ok : checkTreeNode 12 85 8 [1,0,0,2,0,5,6,0,0,4,3] [] [] t12333 = true := by
  dsimp only [t12333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25228_ok,t25229_ok,t25230_ok,t25231_ok,t25232_ok,t25233_ok]
  decide +kernel
def t5204 : CertTree := (.advance 9 11 t12335)
theorem t5204_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,6,4,3] [] [] t5204 = true := by
  dsimp only [t5204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12335_ok]
  decide +kernel
def t5203 : CertTree := (.advance 9 11 t12334)
theorem t5203_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,6,0,4,3] [] [] t5203 = true := by
  dsimp only [t5203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12334_ok]
  decide +kernel
def t5202 : CertTree := (.advance 9 11 t12333)
theorem t5202_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,6,0,0,4,3] [] [] t5202 = true := by
  dsimp only [t5202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12333_ok]
  decide +kernel
def t5201 : CertTree := (.dual 16 [(1,p 0x175d320e61072883906962882),(3,p 0x5d13c739848a1082),(1,p 0x111ce70a1082),(3,p 0x4210)] [])
theorem t5201_ok : checkTreeNode 12 85 7 [1,0,0,2,6,5,0,0,0,4,3] [] [] t5201 = true := by
  decide +kernel
def t5200 : CertTree := (.dual 10002 [(278,p 0x175d320e61e394818a3122082),(833,p 0x175d320e61e314814a3122082),(556,p 0x174d120e61a314814a3122082),(833,p 0x39ce)] [])
theorem t5200_ok : checkTreeNode 12 85 7 [1,0,6,2,0,5,0,0,0,4,3] [] [] t5200 = true := by
  decide +kernel
def t5199 : CertTree := (.conflictDup 0 2 9 11)
theorem t5199_ok : checkTreeNode 12 85 7 [1,6,0,2,0,5,0,0,0,4,3] [] [] t5199 = true := by
  decide +kernel
def t5198 : CertTree := (.dual 48 [(2,p 0x2ebae49cc4472906962882),(1,p 0x2eba641cc3c62905922082),(2,p 0x2eba241cc3c62904922082),(3,p 0x2e8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t5198_ok : checkTreeNode 12 85 7 [1,0,0,2,0,5,0,0,0,4,3] [6] [] t5198 = true := by
  decide +kernel
def t1845 : CertTree := (.branch false t5198 [(1,t5199),(2,t5200),(4,t5201),(6,t5202),(7,t5203),(8,t5204)])
theorem t1845_ok : checkTreeNode 12 85 6 [1,0,0,2,0,5,0,0,0,4,3] [] [] t1845 = true := by
  dsimp only [t1845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5198_ok,t5199_ok,t5200_ok,t5201_ok,t5202_ok,t5203_ok,t5204_ok]
  decide +kernel
end Pure12L85
