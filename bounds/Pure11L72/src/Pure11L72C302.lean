import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218739 : CertTree := (.conflictDup 0 4 7 10)
theorem t218739_ok : checkTreeNode 11 72 14 [5,6,8,1,0,2,10,13,4,3] [] [] t218739 = true := by
  decide +kernel
def t218738 : CertTree := (.conflictDup 1 4 4 6)
theorem t218738_ok : checkTreeNode 11 72 14 [5,6,8,1,13,2,10,0,4,3] [] [] t218738 = true := by
  decide +kernel
def t218737 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218737_ok : checkTreeNode 11 72 14 [5,6,8,1,0,2,10,0,4,3] [13] [] t218737 = true := by
  decide +kernel
def t204751 : CertTree := (.branch false t218737 [(4,t218738),(7,t218739)])
theorem t204751_ok : checkTreeNode 11 72 13 [5,6,8,1,0,2,10,0,4,3] [] [] t204751 = true := by
  dsimp only [t204751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218737_ok,t218738_ok,t218739_ok]
  decide +kernel
def t179546 : CertTree := (.advance 5 7 t204751)
theorem t179546_ok : checkTreeNode 11 72 12 [5,6,8,1,0,2,10,0,4,3] [] [] t179546 = true := by
  dsimp only [t179546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204751_ok]
  decide +kernel
def t145782 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t145782_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,10,2,6,5] [] [] t145782 = true := by
  decide +kernel
def t145781 : CertTree := (.conflictDup 3 5 8 10)
theorem t145781_ok : checkTreeNode 11 72 11 [3,4,0,1,10,9,0,2,6,5] [] [] t145781 = true := by
  decide +kernel
def t145780 : CertTree := (.conflictDup 2 4 8 10)
theorem t145780_ok : checkTreeNode 11 72 11 [3,4,10,1,0,9,0,2,6,5] [] [] t145780 = true := by
  decide +kernel
def t145779 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145779_ok : checkTreeNode 11 72 11 [3,4,0,1,0,9,0,2,6,5] [10] [] t145779 = true := by
  decide +kernel
def t145745 : CertTree := (.conflictDup 5 7 7 10)
theorem t145745_ok : checkTreeNode 11 72 11 [6,8,0,1,0,2,10,5,4,3] [] [] t145745 = true := by
  decide +kernel
def t145744 : CertTree := (.conflictDup 4 6 7 10)
theorem t145744_ok : checkTreeNode 11 72 11 [6,8,0,1,10,2,0,5,4,3] [] [] t145744 = true := by
  decide +kernel
def t145743 : CertTree := (.dual 10000 [(714,p 0x2a51cc3462903146),(1429,p 0x111ce61a3148)] [])
theorem t145743_ok : checkTreeNode 11 72 11 [6,8,10,1,0,2,0,5,4,3] [] [] t145743 = true := by
  decide +kernel
def t145742 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145742_ok : checkTreeNode 11 72 11 [6,8,0,1,0,2,0,5,4,3] [10] [] t145742 = true := by
  decide +kernel
def t145741 : CertTree := (.conflictDup 1 3 7 9)
theorem t145741_ok : checkTreeNode 11 72 11 [5,6,8,1,0,2,0,10,4,3] [] [] t145741 = true := by
  decide +kernel
def t145740 : CertTree := (.advance 0 2 t179546)
theorem t145740_ok : checkTreeNode 11 72 11 [5,6,8,1,0,2,10,0,4,3] [] [] t145740 = true := by
  dsimp only [t145740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179546_ok]
  decide +kernel
def t145739 : CertTree := (.conflictDup 0 2 3 5)
theorem t145739_ok : checkTreeNode 11 72 11 [5,6,8,1,10,2,0,0,4,3] [] [] t145739 = true := by
  decide +kernel
def t145738 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t145738_ok : checkTreeNode 11 72 11 [5,6,8,1,0,2,0,0,4,3] [10] [] t145738 = true := by
  decide +kernel
def t145737 : CertTree := (.conflictDup 5 7 7 10)
theorem t145737_ok : checkTreeNode 11 72 11 [6,7,0,1,0,2,10,4,5,3] [] [] t145737 = true := by
  decide +kernel
def t145736 : CertTree := (.conflictDup 4 6 7 10)
theorem t145736_ok : checkTreeNode 11 72 11 [6,7,0,1,10,2,0,4,5,3] [] [] t145736 = true := by
  decide +kernel
def t145735 : CertTree := (.dual 10001 [(833,p 0x2a49cc3462903146),(834,p 0x2641cc3462902946)] [])
theorem t145735_ok : checkTreeNode 11 72 11 [6,7,10,1,0,2,0,4,5,3] [] [] t145735 = true := by
  decide +kernel
def t145734 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145734_ok : checkTreeNode 11 72 11 [6,7,0,1,0,2,0,4,5,3] [10] [] t145734 = true := by
  decide +kernel
def t106717 : CertTree := (.conflictDup 6 8 8 10)
theorem t106717_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,9,2,6,5] [] [] t106717 = true := by
  decide +kernel
def t106716 : CertTree := (.branch false t145779 [(2,t145780),(4,t145781),(6,t145782)])
theorem t106716_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,0,2,6,5] [] [] t106716 = true := by
  dsimp only [t106716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145779_ok,t145780_ok,t145781_ok,t145782_ok]
  decide +kernel
def t106715 : CertTree := (.dual 2 [(1,p 0x44631820c6),(1,p 0x318c)] [])
theorem t106715_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,0,2,6,5] [] [] t106715 = true := by
  decide +kernel
def t106714 : CertTree := (.conflictDup 1 3 7 10)
theorem t106714_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,0,2,6,5] [] [] t106714 = true := by
  decide +kernel
def t106713 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t106713_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,0,2,6,5] [9] [] t106713 = true := by
  decide +kernel
def t106712 : CertTree := (.conflictDup 5 7 7 10)
theorem t106712_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,9,2,8,5] [] [] t106712 = true := by
  decide +kernel
def t106711 : CertTree := (.conflictDup 4 6 7 10)
theorem t106711_ok : checkTreeNode 11 72 10 [3,4,0,1,9,6,0,2,8,5] [] [] t106711 = true := by
  decide +kernel
def t106710 : CertTree := (.conflictDup 1 3 8 10)
theorem t106710_ok : checkTreeNode 11 72 10 [3,4,9,1,0,6,0,2,8,5] [] [] t106710 = true := by
  decide +kernel
def t106709 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106709_ok : checkTreeNode 11 72 10 [3,4,0,1,0,6,0,2,8,5] [9] [] t106709 = true := by
  decide +kernel
def t106708 : CertTree := (.conflictDup 5 7 8 10)
theorem t106708_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,9,2,8,6] [] [] t106708 = true := by
  decide +kernel
def t106707 : CertTree := (.conflictDup 4 6 8 10)
theorem t106707_ok : checkTreeNode 11 72 10 [3,4,0,1,9,5,0,2,8,6] [] [] t106707 = true := by
  decide +kernel
def t106706 : CertTree := (.conflictDup 1 4 8 10)
theorem t106706_ok : checkTreeNode 11 72 10 [3,4,9,1,0,5,0,2,8,6] [] [] t106706 = true := by
  decide +kernel
def t106705 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106705_ok : checkTreeNode 11 72 10 [3,4,0,1,0,5,0,2,8,6] [9] [] t106705 = true := by
  decide +kernel
def t106672 : CertTree := (.branch false t145742 [(2,t145743),(4,t145744),(6,t145745)])
theorem t106672_ok : checkTreeNode 11 72 10 [6,8,0,1,0,2,0,5,4,3] [] [] t106672 = true := by
  dsimp only [t106672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145742_ok,t145743_ok,t145744_ok,t145745_ok]
  decide +kernel
def t106671 : CertTree := (.conflictDup 0 2 5 7)
theorem t106671_ok : checkTreeNode 11 72 10 [6,5,0,1,0,2,9,8,4,3] [] [] t106671 = true := by
  decide +kernel
def t106670 : CertTree := (.conflictDup 3 6 7 9)
theorem t106670_ok : checkTreeNode 11 72 10 [6,5,0,1,9,2,0,8,4,3] [] [] t106670 = true := by
  decide +kernel
def t106669 : CertTree := (.conflictDup 1 4 7 10)
theorem t106669_ok : checkTreeNode 11 72 10 [6,5,9,1,0,2,0,8,4,3] [] [] t106669 = true := by
  decide +kernel
def t106668 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106668_ok : checkTreeNode 11 72 10 [6,5,0,1,0,2,0,8,4,3] [9] [] t106668 = true := by
  decide +kernel
def t106667 : CertTree := (.conflictDup 0 2 5 7)
theorem t106667_ok : checkTreeNode 11 72 10 [5,6,0,1,0,2,9,8,4,3] [] [] t106667 = true := by
  decide +kernel
def t106666 : CertTree := (.conflictDup 3 6 7 9)
theorem t106666_ok : checkTreeNode 11 72 10 [5,6,0,1,9,2,0,8,4,3] [] [] t106666 = true := by
  decide +kernel
def t106665 : CertTree := (.conflictDup 1 3 7 10)
theorem t106665_ok : checkTreeNode 11 72 10 [5,6,9,1,0,2,0,8,4,3] [] [] t106665 = true := by
  decide +kernel
def t106664 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106664_ok : checkTreeNode 11 72 10 [5,6,0,1,0,2,0,8,4,3] [9] [] t106664 = true := by
  decide +kernel
def t106663 : CertTree := (.dual 9998 [(1034,p 0x1e39482c418820c2),(345,p 0x1a314824418820c2),(345,p 0x34629020c6)] [])
theorem t106663_ok : checkTreeNode 11 72 10 [5,6,0,1,0,2,8,9,4,3] [] [] t106663 = true := by
  decide +kernel
def t106662 : CertTree := (.conflictDup 3 5 5 7)
theorem t106662_ok : checkTreeNode 11 72 10 [5,6,0,1,9,2,8,0,4,3] [] [] t106662 = true := by
  decide +kernel
def t106661 : CertTree := (.conflictDup 2 4 5 7)
theorem t106661_ok : checkTreeNode 11 72 10 [5,6,9,1,0,2,8,0,4,3] [] [] t106661 = true := by
  decide +kernel
def t106660 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106660_ok : checkTreeNode 11 72 10 [5,6,0,1,0,2,8,0,4,3] [9] [] t106660 = true := by
  decide +kernel
def t106659 : CertTree := (.branch false t145738 [(4,t145739),(6,t145740),(7,t145741)])
theorem t106659_ok : checkTreeNode 11 72 10 [5,6,8,1,0,2,0,0,4,3] [] [] t106659 = true := by
  dsimp only [t106659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145738_ok,t145739_ok,t145740_ok,t145741_ok]
  decide +kernel
def t106658 : CertTree := (.branch false t145734 [(2,t145735),(4,t145736),(6,t145737)])
theorem t106658_ok : checkTreeNode 11 72 10 [6,7,0,1,0,2,0,4,5,3] [] [] t106658 = true := by
  dsimp only [t106658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145734_ok,t145735_ok,t145736_ok,t145737_ok]
  decide +kernel
def t67390 : CertTree := (.branch false t106713 [(2,t106714),(4,t106715),(5,t106716),(6,t106717)])
theorem t67390_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,0,2,6,5] [] [] t67390 = true := by
  dsimp only [t67390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106713_ok,t106714_ok,t106715_ok,t106716_ok,t106717_ok]
  decide +kernel
def t67389 : CertTree := (.branch false t106709 [(2,t106710),(4,t106711),(6,t106712)])
theorem t67389_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,0,2,8,5] [] [] t67389 = true := by
  dsimp only [t67389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106709_ok,t106710_ok,t106711_ok,t106712_ok]
  decide +kernel
def t67388 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67388_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,8,2,0,5] [] [] t67388 = true := by
  decide +kernel
def t67387 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67387_ok : checkTreeNode 11 72 9 [3,4,0,1,8,6,0,2,0,5] [] [] t67387 = true := by
  decide +kernel
def t67386 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67386_ok : checkTreeNode 11 72 9 [3,4,8,1,0,6,0,2,0,5] [] [] t67386 = true := by
  decide +kernel
def t67385 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67385_ok : checkTreeNode 11 72 9 [3,4,0,1,0,6,0,2,0,5] [8] [] t67385 = true := by
  decide +kernel
def t67384 : CertTree := (.branch false t106705 [(2,t106706),(4,t106707),(6,t106708)])
theorem t67384_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,0,2,8,6] [] [] t67384 = true := by
  dsimp only [t67384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106705_ok,t106706_ok,t106707_ok,t106708_ok]
  decide +kernel
def t67383 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67383_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,8,2,0,6] [] [] t67383 = true := by
  decide +kernel
def t67382 : CertTree := (.dual 4999 [(147,p 0x54a4a0a94730839441c834618830c2),(147,p 0x54a4a0a92730839441c834618830c2),(147,p 0x54a4a0a92730839441c834518828c2),(1765,p 0x4a52)] [])
theorem t67382_ok : checkTreeNode 11 72 9 [3,4,0,1,8,5,0,2,0,6] [] [] t67382 = true := by
  decide +kernel
def t67381 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t67381_ok : checkTreeNode 11 72 9 [3,4,8,1,0,5,0,2,0,6] [] [] t67381 = true := by
  decide +kernel
def t67380 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t67380_ok : checkTreeNode 11 72 9 [3,4,0,1,0,5,0,2,0,6] [8] [] t67380 = true := by
  decide +kernel
def t67347 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67347_ok : checkTreeNode 11 72 9 [6,0,0,1,0,2,8,5,4,3] [] [] t67347 = true := by
  decide +kernel
def t67346 : CertTree := (.conflictDup 3 5 7 9)
theorem t67346_ok : checkTreeNode 11 72 9 [6,0,0,1,8,2,0,5,4,3] [] [] t67346 = true := by
  decide +kernel
def t67345 : CertTree := (.conflictDup 2 4 7 9)
theorem t67345_ok : checkTreeNode 11 72 9 [6,0,8,1,0,2,0,5,4,3] [] [] t67345 = true := by
  decide +kernel
def t67344 : CertTree := (.advance 7 9 t106672)
theorem t67344_ok : checkTreeNode 11 72 9 [6,8,0,1,0,2,0,5,4,3] [] [] t67344 = true := by
  dsimp only [t67344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106672_ok]
  decide +kernel
def t67343 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67343_ok : checkTreeNode 11 72 9 [6,0,0,1,0,2,0,5,4,3] [8] [] t67343 = true := by
  decide +kernel
def t67342 : CertTree := (.branch false t106668 [(2,t106669),(4,t106670),(6,t106671)])
theorem t67342_ok : checkTreeNode 11 72 9 [6,5,0,1,0,2,0,8,4,3] [] [] t67342 = true := by
  dsimp only [t67342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106668_ok,t106669_ok,t106670_ok,t106671_ok]
  decide +kernel
def t67341 : CertTree := (.dual 10000 [(556,p 0x2a520e29061e394834618820c2),(555,p 0x2a520e29061e394834418820c2)] [])
theorem t67341_ok : checkTreeNode 11 72 9 [6,5,0,1,0,2,8,0,4,3] [] [] t67341 = true := by
  decide +kernel
def t67340 : CertTree := (.conflictDup 0 2 3 6)
theorem t67340_ok : checkTreeNode 11 72 9 [6,5,0,1,8,2,0,0,4,3] [] [] t67340 = true := by
  decide +kernel
def t67339 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67339_ok : checkTreeNode 11 72 9 [6,5,8,1,0,2,0,0,4,3] [] [] t67339 = true := by
  decide +kernel
def t67338 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67338_ok : checkTreeNode 11 72 9 [6,5,0,1,0,2,0,0,4,3] [8] [] t67338 = true := by
  decide +kernel
def t67337 : CertTree := (.conflictDup 5 7 7 9)
theorem t67337_ok : checkTreeNode 11 72 9 [5,0,0,1,0,2,8,6,4,3] [] [] t67337 = true := by
  decide +kernel
def t67336 : CertTree := (.conflictDup 4 6 7 9)
theorem t67336_ok : checkTreeNode 11 72 9 [5,0,0,1,8,2,0,6,4,3] [] [] t67336 = true := by
  decide +kernel
def t67335 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t67335_ok : checkTreeNode 11 72 9 [5,0,8,1,0,2,0,6,4,3] [] [] t67335 = true := by
  decide +kernel
def t67334 : CertTree := (.conflictDup 0 2 7 10)
theorem t67334_ok : checkTreeNode 11 72 9 [5,8,0,1,0,2,0,6,4,3] [] [] t67334 = true := by
  decide +kernel
def t67333 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67333_ok : checkTreeNode 11 72 9 [5,0,0,1,0,2,0,6,4,3] [8] [] t67333 = true := by
  decide +kernel
def t67332 : CertTree := (.branch false t106664 [(2,t106665),(4,t106666),(6,t106667)])
theorem t67332_ok : checkTreeNode 11 72 9 [5,6,0,1,0,2,0,8,4,3] [] [] t67332 = true := by
  dsimp only [t67332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106664_ok,t106665_ok,t106666_ok,t106667_ok]
  decide +kernel
def t67331 : CertTree := (.branch false t106660 [(2,t106661),(4,t106662),(7,t106663)])
theorem t67331_ok : checkTreeNode 11 72 9 [5,6,0,1,0,2,8,0,4,3] [] [] t67331 = true := by
  dsimp only [t67331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106660_ok,t106661_ok,t106662_ok,t106663_ok]
  decide +kernel
def t67330 : CertTree := (.conflictDup 0 2 3 6)
theorem t67330_ok : checkTreeNode 11 72 9 [5,6,0,1,8,2,0,0,4,3] [] [] t67330 = true := by
  decide +kernel
def t67329 : CertTree := (.advance 2 4 t106659)
theorem t67329_ok : checkTreeNode 11 72 9 [5,6,8,1,0,2,0,0,4,3] [] [] t67329 = true := by
  dsimp only [t67329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106659_ok]
  decide +kernel
def t67328 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67328_ok : checkTreeNode 11 72 9 [5,6,0,1,0,2,0,0,4,3] [8] [] t67328 = true := by
  decide +kernel
def t67327 : CertTree := (.advance 7 9 t106658)
theorem t67327_ok : checkTreeNode 11 72 9 [6,7,0,1,0,2,0,4,5,3] [] [] t67327 = true := by
  dsimp only [t67327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106658_ok]
  decide +kernel
def t67326 : CertTree := (.conflictDup 5 7 7 9)
theorem t67326_ok : checkTreeNode 11 72 9 [5,7,0,1,0,2,8,4,6,3] [] [] t67326 = true := by
  decide +kernel
def t67325 : CertTree := (.conflictDup 3 5 8 10)
theorem t67325_ok : checkTreeNode 11 72 9 [5,7,0,1,8,2,0,4,6,3] [] [] t67325 = true := by
  decide +kernel
def t67324 : CertTree := (.conflictDup 2 4 8 10)
theorem t67324_ok : checkTreeNode 11 72 9 [5,7,8,1,0,2,0,4,6,3] [] [] t67324 = true := by
  decide +kernel
def t67323 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67323_ok : checkTreeNode 11 72 9 [5,7,0,1,0,2,0,4,6,3] [8] [] t67323 = true := by
  decide +kernel
def t35929 : CertTree := (.advance 7 9 t67390)
theorem t35929_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,0,2,6,5] [] [] t35929 = true := by
  dsimp only [t35929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67390_ok]
  decide +kernel
def t35928 : CertTree := (.branch false t67385 [(2,t67386),(4,t67387),(6,t67388),(8,t67389)])
theorem t35928_ok : checkTreeNode 11 72 8 [3,4,0,1,0,6,0,2,0,5] [] [] t35928 = true := by
  dsimp only [t35928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67385_ok,t67386_ok,t67387_ok,t67388_ok,t67389_ok]
  decide +kernel
def t35927 : CertTree := (.branch false t67380 [(2,t67381),(4,t67382),(6,t67383),(8,t67384)])
theorem t35927_ok : checkTreeNode 11 72 8 [3,4,0,1,0,5,0,2,0,6] [] [] t35927 = true := by
  dsimp only [t35927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67380_ok,t67381_ok,t67382_ok,t67383_ok,t67384_ok]
  decide +kernel
def t35889 : CertTree := (.branch false t67343 [(1,t67344),(2,t67345),(4,t67346),(6,t67347)])
theorem t35889_ok : checkTreeNode 11 72 8 [6,0,0,1,0,2,0,5,4,3] [] [] t35889 = true := by
  dsimp only [t35889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67343_ok,t67344_ok,t67345_ok,t67346_ok,t67347_ok]
  decide +kernel
def t35888 : CertTree := (.branch false t67338 [(2,t67339),(4,t67340),(6,t67341),(7,t67342)])
theorem t35888_ok : checkTreeNode 11 72 8 [6,5,0,1,0,2,0,0,4,3] [] [] t35888 = true := by
  dsimp only [t35888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67338_ok,t67339_ok,t67340_ok,t67341_ok,t67342_ok]
  decide +kernel
def t35887 : CertTree := (.branch false t67333 [(1,t67334),(2,t67335),(4,t67336),(6,t67337)])
theorem t35887_ok : checkTreeNode 11 72 8 [5,0,0,1,0,2,0,6,4,3] [] [] t35887 = true := by
  dsimp only [t35887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67333_ok,t67334_ok,t67335_ok,t67336_ok,t67337_ok]
  decide +kernel
def t35886 : CertTree := (.branch false t67328 [(2,t67329),(4,t67330),(6,t67331),(7,t67332)])
theorem t35886_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,0,0,4,3] [] [] t35886 = true := by
  dsimp only [t35886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67328_ok,t67329_ok,t67330_ok,t67331_ok,t67332_ok]
  decide +kernel
def t35885 : CertTree := (.conflictDup 5 7 7 9)
theorem t35885_ok : checkTreeNode 11 72 8 [6,0,0,1,0,2,7,4,5,3] [] [] t35885 = true := by
  decide +kernel
def t35884 : CertTree := (.conflictDup 3 5 8 10)
theorem t35884_ok : checkTreeNode 11 72 8 [6,0,0,1,7,2,0,4,5,3] [] [] t35884 = true := by
  decide +kernel
def t35883 : CertTree := (.conflictDup 2 4 8 10)
theorem t35883_ok : checkTreeNode 11 72 8 [6,0,7,1,0,2,0,4,5,3] [] [] t35883 = true := by
  decide +kernel
def t35882 : CertTree := (.advance 8 10 t67327)
theorem t35882_ok : checkTreeNode 11 72 8 [6,7,0,1,0,2,0,4,5,3] [] [] t35882 = true := by
  dsimp only [t35882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67327_ok]
  decide +kernel
def t35881 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35881_ok : checkTreeNode 11 72 8 [6,0,0,1,0,2,0,4,5,3] [7] [] t35881 = true := by
  decide +kernel
def t35880 : CertTree := (.conflictDup 0 2 7 9)
theorem t35880_ok : checkTreeNode 11 72 8 [6,5,0,1,0,2,0,4,7,3] [] [] t35880 = true := by
  decide +kernel
def t35879 : CertTree := (.conflictDup 0 2 6 8)
theorem t35879_ok : checkTreeNode 11 72 8 [6,5,0,1,0,2,7,4,0,3] [] [] t35879 = true := by
  decide +kernel
def t35878 : CertTree := (.dual 40 [(3,p 0x54a4a0a94730839441c834618830c2),(2,p 0xa94940739c20c6),(2,p 0xa4a439ce),(2,p 0x5252)] [])
theorem t35878_ok : checkTreeNode 11 72 8 [6,5,0,1,7,2,0,4,0,3] [] [] t35878 = true := by
  decide +kernel
def t35877 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35877_ok : checkTreeNode 11 72 8 [6,5,7,1,0,2,0,4,0,3] [] [] t35877 = true := by
  decide +kernel
def t35876 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35876_ok : checkTreeNode 11 72 8 [6,5,0,1,0,2,0,4,0,3] [7] [] t35876 = true := by
  decide +kernel
def t35875 : CertTree := (.conflictDup 5 7 8 10)
theorem t35875_ok : checkTreeNode 11 72 8 [5,0,0,1,0,2,7,4,6,3] [] [] t35875 = true := by
  decide +kernel
def t35874 : CertTree := (.conflictDup 4 6 8 10)
theorem t35874_ok : checkTreeNode 11 72 8 [5,0,0,1,7,2,0,4,6,3] [] [] t35874 = true := by
  decide +kernel
def t35873 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35873_ok : checkTreeNode 11 72 8 [5,0,7,1,0,2,0,4,6,3] [] [] t35873 = true := by
  decide +kernel
def t35872 : CertTree := (.branch false t67323 [(2,t67324),(4,t67325),(6,t67326)])
theorem t35872_ok : checkTreeNode 11 72 8 [5,7,0,1,0,2,0,4,6,3] [] [] t35872 = true := by
  dsimp only [t35872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67323_ok,t67324_ok,t67325_ok,t67326_ok]
  decide +kernel
def t35871 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35871_ok : checkTreeNode 11 72 8 [5,0,0,1,0,2,0,4,6,3] [7] [] t35871 = true := by
  decide +kernel
def t35870 : CertTree := (.conflictDup 0 2 7 9)
theorem t35870_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,0,4,7,3] [] [] t35870 = true := by
  decide +kernel
def t35869 : CertTree := (.conflictDup 0 2 6 8)
theorem t35869_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,7,4,0,3] [] [] t35869 = true := by
  decide +kernel
def t35868 : CertTree := (.dual 40 [(3,p 0x54a4a0a94730839441c834618830c2),(2,p 0xa94940739c20c6),(2,p 0xa4a439ce),(2,p 0x5252)] [])
theorem t35868_ok : checkTreeNode 11 72 8 [5,6,0,1,7,2,0,4,0,3] [] [] t35868 = true := by
  decide +kernel
def t35867 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35867_ok : checkTreeNode 11 72 8 [5,6,7,1,0,2,0,4,0,3] [] [] t35867 = true := by
  decide +kernel
def t35866 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35866_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,0,4,0,3] [7] [] t35866 = true := by
  decide +kernel
def t16459 : CertTree := (.advance 0 2 t35929)
theorem t16459_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,0,2,6,5] [] [] t16459 = true := by
  dsimp only [t16459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35929_ok]
  decide +kernel
def t16458 : CertTree := (.dual 9999 [(465,p 0xa94940a49caa241482c518828c2),(233,p 0xa94940a49c89e31482c418820c2),(697,p 0xa94940a49c89a314824418820c2),(349,p 0x132528162948)] [])
theorem t16458_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,6,2,0,5] [] [] t16458 = true := by
  decide +kernel
def t16457 : CertTree := (.advance 0 2 t35928)
theorem t16457_ok : checkTreeNode 11 72 7 [3,4,0,1,0,6,0,2,0,5] [] [] t16457 = true := by
  dsimp only [t16457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35928_ok]
  decide +kernel
def t16456 : CertTree := (.conflictDup 0 2 3 5)
theorem t16456_ok : checkTreeNode 11 72 7 [3,4,0,1,6,0,0,2,0,5] [] [] t16456 = true := by
  decide +kernel
def t16455 : CertTree := (.conflictDup 0 2 2 4)
theorem t16455_ok : checkTreeNode 11 72 7 [3,4,6,1,0,0,0,2,0,5] [] [] t16455 = true := by
  decide +kernel
def t16454 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16454_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,0,2,0,5] [6] [] t16454 = true := by
  decide +kernel
def t16453 : CertTree := (.advance 0 2 t35927)
theorem t16453_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,2,0,6] [] [] t16453 = true := by
  dsimp only [t16453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35927_ok]
  decide +kernel
def t16452 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16452_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,2,6,0] [] [] t16452 = true := by
  decide +kernel
def t16451 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e292622394834518828c2),(2,p 0xaaa525029271e31482c418820c2),(2,p 0x55529281a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t16451_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,6,2,0,0] [] [] t16451 = true := by
  decide +kernel
def t16450 : CertTree := (.conflictDup 0 2 3 5)
theorem t16450_ok : checkTreeNode 11 72 7 [3,4,0,1,6,5,0,2,0,0] [] [] t16450 = true := by
  decide +kernel
def t16449 : CertTree := (.conflictDup 0 2 2 4)
theorem t16449_ok : checkTreeNode 11 72 7 [3,4,6,1,0,5,0,2,0,0] [] [] t16449 = true := by
  decide +kernel
def t16448 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t16448_ok : checkTreeNode 11 72 7 [3,4,0,1,0,5,0,2,0,0] [6] [] t16448 = true := by
  decide +kernel
def t16393 : CertTree := (.dual 30 [(1,p 0x88e520d2cb),(2,p 0x78c520b249),(2,p 0x68a52071c7),(1,p 0x294a145),(9,p 0x3)] [])
theorem t16393_ok : checkTreeNode 11 72 7 [0,0,0,1,0,2,6,5,4,3] [] [] t16393 = true := by
  decide +kernel
def t16392 : CertTree := (.conflictDup 3 5 8 10)
theorem t16392_ok : checkTreeNode 11 72 7 [0,0,0,1,6,2,0,5,4,3] [] [] t16392 = true := by
  decide +kernel
def t16391 : CertTree := (.conflictDup 2 4 8 10)
theorem t16391_ok : checkTreeNode 11 72 7 [0,0,6,1,0,2,0,5,4,3] [] [] t16391 = true := by
  decide +kernel
def t16390 : CertTree := (.dual 9999 [(937,p 0x2a51cc3c72906883109),(625,p 0x39ce3462904883105),(5001,p 0x3)] [])
theorem t16390_ok : checkTreeNode 11 72 7 [0,6,0,1,0,2,0,5,4,3] [] [] t16390 = true := by
  decide +kernel
def t16389 : CertTree := (.advance 8 10 t35889)
theorem t16389_ok : checkTreeNode 11 72 7 [6,0,0,1,0,2,0,5,4,3] [] [] t16389 = true := by
  dsimp only [t16389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35889_ok]
  decide +kernel
def t16388 : CertTree := (.dual 30 [(1,p 0x54a39888e520d2cb),(2,p 0x54839878c520b249),(2,p 0x3c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t16388_ok : checkTreeNode 11 72 7 [0,0,0,1,0,2,0,5,4,3] [6] [] t16388 = true := by
  decide +kernel
def t16387 : CertTree := (.dual 9999 [(937,p 0x2a51cc3c72906883109),(625,p 0x39ce3462904883105),(5001,p 0x3)] [])
theorem t16387_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,0,6,4,3] [] [] t16387 = true := by
  decide +kernel
def t16386 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16386_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,6,0,4,3] [] [] t16386 = true := by
  decide +kernel
def t16385 : CertTree := (.conflictDup 3 5 8 10)
theorem t16385_ok : checkTreeNode 11 72 7 [0,5,0,1,6,2,0,0,4,3] [] [] t16385 = true := by
  decide +kernel
def t16384 : CertTree := (.conflictDup 2 4 8 10)
theorem t16384_ok : checkTreeNode 11 72 7 [0,5,6,1,0,2,0,0,4,3] [] [] t16384 = true := by
  decide +kernel
def t16383 : CertTree := (.advance 8 10 t35888)
theorem t16383_ok : checkTreeNode 11 72 7 [6,5,0,1,0,2,0,0,4,3] [] [] t16383 = true := by
  dsimp only [t16383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35888_ok]
  decide +kernel
def t16382 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16382_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,0,0,4,3] [6] [] t16382 = true := by
  decide +kernel
def t16381 : CertTree := (.advance 8 10 t35887)
theorem t16381_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,6,4,3] [] [] t16381 = true := by
  dsimp only [t16381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35887_ok]
  decide +kernel
def t16380 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16380_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,6,0,4,3] [] [] t16380 = true := by
  decide +kernel
def t16379 : CertTree := (.conflictDup 3 5 8 10)
theorem t16379_ok : checkTreeNode 11 72 7 [5,0,0,1,6,2,0,0,4,3] [] [] t16379 = true := by
  decide +kernel
def t16378 : CertTree := (.conflictDup 2 4 8 10)
theorem t16378_ok : checkTreeNode 11 72 7 [5,0,6,1,0,2,0,0,4,3] [] [] t16378 = true := by
  decide +kernel
def t16377 : CertTree := (.advance 8 10 t35886)
theorem t16377_ok : checkTreeNode 11 72 7 [5,6,0,1,0,2,0,0,4,3] [] [] t16377 = true := by
  dsimp only [t16377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35886_ok]
  decide +kernel
def t16376 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16376_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,0,4,3] [6] [] t16376 = true := by
  decide +kernel
def t16375 : CertTree := (.conflictDup 5 7 8 10)
theorem t16375_ok : checkTreeNode 11 72 7 [0,0,0,1,0,2,6,4,5,3] [] [] t16375 = true := by
  decide +kernel
def t16374 : CertTree := (.conflictDup 4 6 8 10)
theorem t16374_ok : checkTreeNode 11 72 7 [0,0,0,1,6,2,0,4,5,3] [] [] t16374 = true := by
  decide +kernel
def t16373 : CertTree := (.dual 30 [(1,p 0x2a51cc44729031462cb),(2,p 0x2a41cc3c62902946249),(2,p 0xf1ce61a29481c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t16373_ok : checkTreeNode 11 72 7 [0,0,6,1,0,2,0,4,5,3] [] [] t16373 = true := by
  decide +kernel
def t16372 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16372_ok : checkTreeNode 11 72 7 [0,6,0,1,0,2,0,4,5,3] [] [] t16372 = true := by
  decide +kernel
def t16371 : CertTree := (.branch false t35881 [(1,t35882),(2,t35883),(4,t35884),(6,t35885)])
theorem t16371_ok : checkTreeNode 11 72 7 [6,0,0,1,0,2,0,4,5,3] [] [] t16371 = true := by
  dsimp only [t16371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35881_ok,t35882_ok,t35883_ok,t35884_ok,t35885_ok]
  decide +kernel
def t16370 : CertTree := (.dual 30 [(1,p 0x54a39888e520d2cb),(2,p 0x54839878c520b249),(2,p 0x3c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t16370_ok : checkTreeNode 11 72 7 [0,0,0,1,0,2,0,4,5,3] [6] [] t16370 = true := by
  decide +kernel
def t16369 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16369_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,0,4,6,3] [] [] t16369 = true := by
  decide +kernel
def t16368 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t16368_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,6,4,0,3] [] [] t16368 = true := by
  decide +kernel
def t16367 : CertTree := (.dual 30 [(1,p 0xa94941528e610728739068a310b),(2,p 0x54a4a0a9073073945883109),(2,p 0x2a52503c73983863107),(1,p 0x29290e7385),(9,p 0x3)] [])
theorem t16367_ok : checkTreeNode 11 72 7 [0,5,0,1,6,2,0,4,0,3] [] [] t16367 = true := by
  decide +kernel
def t16366 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16366_ok : checkTreeNode 11 72 7 [0,5,6,1,0,2,0,4,0,3] [] [] t16366 = true := by
  decide +kernel
def t16365 : CertTree := (.branch false t35876 [(2,t35877),(4,t35878),(6,t35879),(8,t35880)])
theorem t16365_ok : checkTreeNode 11 72 7 [6,5,0,1,0,2,0,4,0,3] [] [] t16365 = true := by
  dsimp only [t16365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35876_ok,t35877_ok,t35878_ok,t35879_ok,t35880_ok]
  decide +kernel
def t16364 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16364_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,0,4,0,3] [6] [] t16364 = true := by
  decide +kernel
def t16363 : CertTree := (.branch false t35871 [(1,t35872),(2,t35873),(4,t35874),(6,t35875)])
theorem t16363_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,4,6,3] [] [] t16363 = true := by
  dsimp only [t16363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35871_ok,t35872_ok,t35873_ok,t35874_ok,t35875_ok]
  decide +kernel
def t16362 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16362_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,6,4,0,3] [] [] t16362 = true := by
  decide +kernel
def t16361 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16361_ok : checkTreeNode 11 72 7 [5,0,0,1,6,2,0,4,0,3] [] [] t16361 = true := by
  decide +kernel
def t16360 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16360_ok : checkTreeNode 11 72 7 [5,0,6,1,0,2,0,4,0,3] [] [] t16360 = true := by
  decide +kernel
def t16359 : CertTree := (.branch false t35866 [(2,t35867),(4,t35868),(6,t35869),(8,t35870)])
theorem t16359_ok : checkTreeNode 11 72 7 [5,6,0,1,0,2,0,4,0,3] [] [] t16359 = true := by
  dsimp only [t16359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35866_ok,t35867_ok,t35868_ok,t35869_ok,t35870_ok]
  decide +kernel
def t16358 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16358_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,4,0,3] [6] [] t16358 = true := by
  decide +kernel
def t5747 : CertTree := (.branch false t16454 [(2,t16455),(4,t16456),(5,t16457),(6,t16458),(8,t16459)])
theorem t5747_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,2,0,5] [] [] t5747 = true := by
  dsimp only [t5747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16454_ok,t16455_ok,t16456_ok,t16457_ok,t16458_ok,t16459_ok]
  decide +kernel
def t5746 : CertTree := (.conflictDup 0 2 7 9)
theorem t5746_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,2,5,0] [] [] t5746 = true := by
  decide +kernel
def t5745 : CertTree := (.conflictDup 0 2 6 8)
theorem t5745_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,5,2,0,0] [] [] t5745 = true := by
  decide +kernel
def t5744 : CertTree := (.branch false t16448 [(2,t16449),(4,t16450),(6,t16451),(8,t16452),(9,t16453)])
theorem t5744_ok : checkTreeNode 11 72 6 [3,4,0,1,0,5,0,2,0,0] [] [] t5744 = true := by
  dsimp only [t5744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16448_ok,t16449_ok,t16450_ok,t16451_ok,t16452_ok,t16453_ok]
  decide +kernel
def t5743 : CertTree := (.dual 9998 [(816,p 0x2aa9494154c8314418834518828c2),(102,p 0x2aa94941544731439882c518828c2),(102,p 0x2aa94941134631431882c518828c2),(3266,p 0x2a4a52)] [])
theorem t5743_ok : checkTreeNode 11 72 6 [3,4,0,1,5,0,0,2,0,0] [] [] t5743 = true := by
  decide +kernel
def t5742 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t5742_ok : checkTreeNode 11 72 6 [3,4,5,1,0,0,0,2,0,0] [] [] t5742 = true := by
  decide +kernel
def t5741 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t5741_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,0,2,0,0] [5] [] t5741 = true := by
  decide +kernel
def t5698 : CertTree := (.branch false t16388 [(0,t16389),(1,t16390),(2,t16391),(4,t16392),(6,t16393)])
theorem t5698_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,5,4,3] [] [] t5698 = true := by
  dsimp only [t5698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16388_ok,t16389_ok,t16390_ok,t16391_ok,t16392_ok,t16393_ok]
  decide +kernel
def t5697 : CertTree := (.conflictDup 5 7 8 10)
theorem t5697_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,5,0,4,3] [] [] t5697 = true := by
  decide +kernel
def t5696 : CertTree := (.conflictDup 4 6 8 10)
theorem t5696_ok : checkTreeNode 11 72 6 [0,0,0,1,5,2,0,0,4,3] [] [] t5696 = true := by
  decide +kernel
def t5695 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t5695_ok : checkTreeNode 11 72 6 [0,0,5,1,0,2,0,0,4,3] [] [] t5695 = true := by
  decide +kernel
def t5694 : CertTree := (.branch false t16382 [(0,t16383),(2,t16384),(4,t16385),(6,t16386),(7,t16387)])
theorem t5694_ok : checkTreeNode 11 72 6 [0,5,0,1,0,2,0,0,4,3] [] [] t5694 = true := by
  dsimp only [t5694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16382_ok,t16383_ok,t16384_ok,t16385_ok,t16386_ok,t16387_ok]
  decide +kernel
def t5693 : CertTree := (.branch false t16376 [(1,t16377),(2,t16378),(4,t16379),(6,t16380),(7,t16381)])
theorem t5693_ok : checkTreeNode 11 72 6 [5,0,0,1,0,2,0,0,4,3] [] [] t5693 = true := by
  dsimp only [t5693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16376_ok,t16377_ok,t16378_ok,t16379_ok,t16380_ok,t16381_ok]
  decide +kernel
def t5692 : CertTree := (.dual 30 [(1,p 0x1554a39888e520d2cb),(2,p 0x1554839878c520b249),(2,p 0x153c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t5692_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,0,4,3] [5] [] t5692 = true := by
  decide +kernel
def t5691 : CertTree := (.branch false t16370 [(0,t16371),(1,t16372),(2,t16373),(4,t16374),(6,t16375)])
theorem t5691_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,4,5,3] [] [] t5691 = true := by
  dsimp only [t5691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16370_ok,t16371_ok,t16372_ok,t16373_ok,t16374_ok,t16375_ok]
  decide +kernel
def t5690 : CertTree := (.dual 10001 [(263,p 0x15292814938a49888e520d2cb),(1053,p 0xa94940a49c78c520b249),(789,p 0xa4a4294a145),(2895,p 0x3)] [])
theorem t5690_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,5,4,0,3] [] [] t5690 = true := by
  decide +kernel
def t5689 : CertTree := (.dual 10005 [(556,p 0x1529282a51cc28e50e720d34d),(555,p 0xa94940f1ce60e72871c7),(556,p 0x54a4a078e73071c7),(3333,p 0x3)] [])
theorem t5689_ok : checkTreeNode 11 72 6 [0,0,0,1,5,2,0,4,0,3] [] [] t5689 = true := by
  decide +kernel
def t5688 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5688_ok : checkTreeNode 11 72 6 [0,0,5,1,0,2,0,4,0,3] [] [] t5688 = true := by
  decide +kernel
def t5687 : CertTree := (.branch false t16364 [(0,t16365),(2,t16366),(4,t16367),(6,t16368),(8,t16369)])
theorem t5687_ok : checkTreeNode 11 72 6 [0,5,0,1,0,2,0,4,0,3] [] [] t5687 = true := by
  dsimp only [t5687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16364_ok,t16365_ok,t16366_ok,t16367_ok,t16368_ok,t16369_ok]
  decide +kernel
def t5686 : CertTree := (.branch false t16358 [(1,t16359),(2,t16360),(4,t16361),(6,t16362),(8,t16363)])
theorem t5686_ok : checkTreeNode 11 72 6 [5,0,0,1,0,2,0,4,0,3] [] [] t5686 = true := by
  dsimp only [t5686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16358_ok,t16359_ok,t16360_ok,t16361_ok,t16362_ok,t16363_ok]
  decide +kernel
def t5685 : CertTree := (.dual 30 [(1,p 0x2a525054a39888e520d2cb),(2,p 0x2a525054839878c520b249),(2,p 0x2a52503c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t5685_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,4,0,3] [5] [] t5685 = true := by
  decide +kernel
def t1565 : CertTree := (.dual 10002 [(870,p 0x55529282a99062883106962882),(144,p 0x55529282668c62863105962882),(943,p 0x55325280a1082),(1304,p 0x2a4a52),(3840,p 0x5294)] [])
theorem t1565_ok : checkTreeNode 11 72 5 [3,0,0,1,4,0,0,2,0,0] [] [] t1565 = true := by
  decide +kernel
def t1564 : CertTree := (.dual 10002 [(833,p 0x55529282a89e314818a3122082),(834,p 0x55529282689a314814a3122082),(416,p 0xaa64a50)] [])
theorem t1564_ok : checkTreeNode 11 72 5 [3,0,4,1,0,0,0,2,0,0] [] [] t1564 = true := by
  decide +kernel
def t1563 : CertTree := (.branch false t5741 [(2,t5742),(4,t5743),(5,t5744),(6,t5745),(8,t5746),(9,t5747)])
theorem t1563_ok : checkTreeNode 11 72 5 [3,4,0,1,0,0,0,2,0,0] [] [] t1563 = true := by
  dsimp only [t1563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5741_ok,t5742_ok,t5743_ok,t5744_ok,t5745_ok,t5746_ok,t5747_ok]
  decide +kernel
def t1562 : CertTree := (.dual 30 [(1,p 0xaaa52505554472906962882),(2,p 0xaaa52505513c62905922082),(2,p 0xaaa52503cf34529038e1882),(1,p 0x2a52523cd14a50a1082),(9,p 0x5294)] [])
theorem t1562_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,2,0,0] [4] [] t1562 = true := by
  decide +kernel
def t1545 : CertTree := (.branch false t5692 [(0,t5693),(1,t5694),(2,t5695),(4,t5696),(6,t5697),(7,t5698)])
theorem t1545_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,0,4,3] [] [] t1545 = true := by
  dsimp only [t1545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5692_ok,t5693_ok,t5694_ok,t5695_ok,t5696_ok,t5697_ok,t5698_ok]
  decide +kernel
def t1544 : CertTree := (.branch false t5685 [(0,t5686),(1,t5687),(2,t5688),(4,t5689),(6,t5690),(8,t5691)])
theorem t1544_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,4,0,3] [] [] t1544 = true := by
  dsimp only [t1544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5685_ok,t5686_ok,t5687_ok,t5688_ok,t5689_ok,t5690_ok,t5691_ok]
  decide +kernel
end Pure11L72
