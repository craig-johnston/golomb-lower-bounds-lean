import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230541 : CertTree := (.conflictDup 0 4 6 10)
theorem t230541_ok : checkTreeNode 11 72 19 [3,5,18,1,6,10,12,2,9,4] [] [] t230541 = true := by
  decide +kernel
def t230540 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230540_ok : checkTreeNode 11 72 19 [3,5,0,1,6,10,12,2,9,4] [18] [] t230540 = true := by
  decide +kernel
def t230267 : CertTree := (.branch false t230540 [(2,t230541)])
theorem t230267_ok : checkTreeNode 11 72 18 [3,5,0,1,6,10,12,2,9,4] [] [] t230267 = true := by
  dsimp only [t230267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230540_ok,t230541_ok]
  decide +kernel
def t229666 : CertTree := (.advance 3 6 t230267)
theorem t229666_ok : checkTreeNode 11 72 17 [3,5,0,1,6,10,12,2,9,4] [] [] t229666 = true := by
  dsimp only [t229666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230267_ok]
  decide +kernel
def t228172 : CertTree := (.advance 4 6 t229666)
theorem t228172_ok : checkTreeNode 11 72 16 [3,5,0,1,6,10,12,2,9,4] [] [] t228172 = true := by
  dsimp only [t228172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229666_ok]
  decide +kernel
def t225168 : CertTree := (.conflictDup 3 6 6 9)
theorem t225168_ok : checkTreeNode 11 72 15 [3,5,0,1,6,14,10,2,9,4] [] [] t225168 = true := by
  decide +kernel
def t225167 : CertTree := (.conflictDup 2 4 7 10)
theorem t225167_ok : checkTreeNode 11 72 15 [3,5,14,1,6,0,10,2,9,4] [] [] t225167 = true := by
  decide +kernel
def t225166 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225166_ok : checkTreeNode 11 72 15 [3,5,0,1,6,0,10,2,9,4] [14] [] t225166 = true := by
  decide +kernel
def t225165 : CertTree := (.advance 7 10 t228172)
theorem t225165_ok : checkTreeNode 11 72 15 [3,5,0,1,6,10,12,2,9,4] [] [] t225165 = true := by
  dsimp only [t225165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228172_ok]
  decide +kernel
def t218792 : CertTree := (.branch false t225166 [(2,t225167),(5,t225168)])
theorem t218792_ok : checkTreeNode 11 72 14 [3,5,0,1,6,0,10,2,9,4] [] [] t218792 = true := by
  dsimp only [t218792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225166_ok,t225167_ok,t225168_ok]
  decide +kernel
def t218791 : CertTree := (.advance 6 8 t225165)
theorem t218791_ok : checkTreeNode 11 72 14 [3,5,0,1,6,10,12,2,9,4] [] [] t218791 = true := by
  dsimp only [t218791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225165_ok]
  decide +kernel
def t218790 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t218790_ok : checkTreeNode 11 72 14 [3,5,0,1,6,13,9,2,10,4] [] [] t218790 = true := by
  decide +kernel
def t218789 : CertTree := (.conflictDup 2 4 8 10)
theorem t218789_ok : checkTreeNode 11 72 14 [3,5,13,1,6,0,9,2,10,4] [] [] t218789 = true := by
  decide +kernel
def t218788 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218788_ok : checkTreeNode 11 72 14 [3,5,0,1,6,0,9,2,10,4] [13] [] t218788 = true := by
  decide +kernel
def t204772 : CertTree := (.advance 8 10 t218792)
theorem t204772_ok : checkTreeNode 11 72 13 [3,5,0,1,6,0,10,2,9,4] [] [] t204772 = true := by
  dsimp only [t204772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218792_ok]
  decide +kernel
def t204771 : CertTree := (.advance 8 10 t218791)
theorem t204771_ok : checkTreeNode 11 72 13 [3,5,0,1,6,10,12,2,9,4] [] [] t204771 = true := by
  dsimp only [t204771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218791_ok]
  decide +kernel
def t204770 : CertTree := (.conflictDup 2 4 8 10)
theorem t204770_ok : checkTreeNode 11 72 13 [3,5,12,1,6,10,0,2,9,4] [] [] t204770 = true := by
  decide +kernel
def t204769 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t204769_ok : checkTreeNode 11 72 13 [3,5,0,1,6,10,0,2,9,4] [12] [] t204769 = true := by
  decide +kernel
def t204768 : CertTree := (.branch false t218788 [(2,t218789),(5,t218790)])
theorem t204768_ok : checkTreeNode 11 72 13 [3,5,0,1,6,0,9,2,10,4] [] [] t204768 = true := by
  dsimp only [t204768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218788_ok,t218789_ok,t218790_ok]
  decide +kernel
def t179582 : CertTree := (.advance 6 8 t204772)
theorem t179582_ok : checkTreeNode 11 72 12 [3,5,0,1,6,0,10,2,9,4] [] [] t179582 = true := by
  dsimp only [t179582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204772_ok]
  decide +kernel
def t179581 : CertTree := (.branch false t204769 [(2,t204770),(6,t204771)])
theorem t179581_ok : checkTreeNode 11 72 12 [3,5,0,1,6,10,0,2,9,4] [] [] t179581 = true := by
  dsimp only [t179581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204769_ok,t204770_ok,t204771_ok]
  decide +kernel
def t179580 : CertTree := (.advance 7 9 t204768)
theorem t179580_ok : checkTreeNode 11 72 12 [3,5,0,1,6,0,9,2,10,4] [] [] t179580 = true := by
  dsimp only [t179580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204768_ok]
  decide +kernel
def t145802 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t145802_ok : checkTreeNode 11 72 11 [3,5,0,1,0,6,10,2,7,4] [] [] t145802 = true := by
  decide +kernel
def t145801 : CertTree := (.conflictDup 3 5 8 10)
theorem t145801_ok : checkTreeNode 11 72 11 [3,5,0,1,10,6,0,2,7,4] [] [] t145801 = true := by
  decide +kernel
def t145800 : CertTree := (.conflictDup 2 4 8 10)
theorem t145800_ok : checkTreeNode 11 72 11 [3,5,10,1,0,6,0,2,7,4] [] [] t145800 = true := by
  decide +kernel
def t145799 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145799_ok : checkTreeNode 11 72 11 [3,5,0,1,0,6,0,2,7,4] [10] [] t145799 = true := by
  decide +kernel
def t145798 : CertTree := (.advance 7 9 t179582)
theorem t145798_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,10,2,9,4] [] [] t145798 = true := by
  dsimp only [t145798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179582_ok]
  decide +kernel
def t145797 : CertTree := (.advance 7 9 t179581)
theorem t145797_ok : checkTreeNode 11 72 11 [3,5,0,1,6,10,0,2,9,4] [] [] t145797 = true := by
  dsimp only [t145797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179581_ok]
  decide +kernel
def t145796 : CertTree := (.conflictDup 1 3 7 10)
theorem t145796_ok : checkTreeNode 11 72 11 [3,5,10,1,6,0,0,2,9,4] [] [] t145796 = true := by
  decide +kernel
def t145795 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145795_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,0,2,9,4] [10] [] t145795 = true := by
  decide +kernel
def t145794 : CertTree := (.advance 6 8 t179580)
theorem t145794_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,9,2,10,4] [] [] t145794 = true := by
  dsimp only [t145794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179580_ok]
  decide +kernel
def t145793 : CertTree := (.dual 11 [(1,p 0xa94940a49c524c34618828c2)] [])
theorem t145793_ok : checkTreeNode 11 72 11 [3,5,0,1,6,10,9,2,0,4] [] [] t145793 = true := by
  decide +kernel
def t145792 : CertTree := (.conflictDup 2 4 6 8)
theorem t145792_ok : checkTreeNode 11 72 11 [3,5,10,1,6,0,9,2,0,4] [] [] t145792 = true := by
  decide +kernel
def t145791 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145791_ok : checkTreeNode 11 72 11 [3,5,0,1,6,0,9,2,0,4] [10] [] t145791 = true := by
  decide +kernel
def t145790 : CertTree := (.conflictDup 3 6 7 10)
theorem t145790_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,0,2,10,4] [] [] t145790 = true := by
  decide +kernel
def t145789 : CertTree := (.dual 11 [(1,p 0xa94940a49c524c34618828c2)] [])
theorem t145789_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,10,2,0,4] [] [] t145789 = true := by
  decide +kernel
def t145788 : CertTree := (.conflictDup 1 3 4 6)
theorem t145788_ok : checkTreeNode 11 72 11 [3,5,10,1,6,9,0,2,0,4] [] [] t145788 = true := by
  decide +kernel
def t145787 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145787_ok : checkTreeNode 11 72 11 [3,5,0,1,6,9,0,2,0,4] [10] [] t145787 = true := by
  decide +kernel
def t145786 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t145786_ok : checkTreeNode 11 72 11 [3,5,0,1,0,4,10,2,7,6] [] [] t145786 = true := by
  decide +kernel
def t145785 : CertTree := (.conflictDup 3 6 7 10)
theorem t145785_ok : checkTreeNode 11 72 11 [3,5,0,1,10,4,0,2,7,6] [] [] t145785 = true := by
  decide +kernel
def t145784 : CertTree := (.conflictDup 1 3 7 10)
theorem t145784_ok : checkTreeNode 11 72 11 [3,5,10,1,0,4,0,2,7,6] [] [] t145784 = true := by
  decide +kernel
def t145783 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145783_ok : checkTreeNode 11 72 11 [3,5,0,1,0,4,0,2,7,6] [10] [] t145783 = true := by
  decide +kernel
def t106728 : CertTree := (.branch false t145799 [(2,t145800),(4,t145801),(6,t145802)])
theorem t106728_ok : checkTreeNode 11 72 10 [3,5,0,1,0,6,0,2,7,4] [] [] t106728 = true := by
  dsimp only [t106728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145799_ok,t145800_ok,t145801_ok,t145802_ok]
  decide +kernel
def t106727 : CertTree := (.branch false t145795 [(2,t145796),(5,t145797),(6,t145798)])
theorem t106727_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,0,2,9,4] [] [] t106727 = true := by
  dsimp only [t106727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145795_ok,t145796_ok,t145797_ok,t145798_ok]
  decide +kernel
def t106726 : CertTree := (.branch false t145791 [(2,t145792),(5,t145793),(8,t145794)])
theorem t106726_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,9,2,0,4] [] [] t106726 = true := by
  dsimp only [t106726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145791_ok,t145792_ok,t145793_ok,t145794_ok]
  decide +kernel
def t106725 : CertTree := (.branch false t145787 [(2,t145788),(6,t145789),(8,t145790)])
theorem t106725_ok : checkTreeNode 11 72 10 [3,5,0,1,6,9,0,2,0,4] [] [] t106725 = true := by
  dsimp only [t106725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145787_ok,t145788_ok,t145789_ok,t145790_ok]
  decide +kernel
def t106724 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t106724_ok : checkTreeNode 11 72 10 [3,5,9,1,6,0,0,2,0,4] [] [] t106724 = true := by
  decide +kernel
def t106723 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t106723_ok : checkTreeNode 11 72 10 [3,5,0,1,6,0,0,2,0,4] [9] [] t106723 = true := by
  decide +kernel
def t106722 : CertTree := (.conflictDup 6 8 8 10)
theorem t106722_ok : checkTreeNode 11 72 10 [3,7,0,1,0,4,9,2,6,5] [] [] t106722 = true := by
  decide +kernel
def t106721 : CertTree := (.conflictDup 4 6 7 10)
theorem t106721_ok : checkTreeNode 11 72 10 [3,7,0,1,9,4,0,2,6,5] [] [] t106721 = true := by
  decide +kernel
def t106720 : CertTree := (.conflictDup 0 2 2 4)
theorem t106720_ok : checkTreeNode 11 72 10 [3,7,9,1,0,4,0,2,6,5] [] [] t106720 = true := by
  decide +kernel
def t106719 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106719_ok : checkTreeNode 11 72 10 [3,7,0,1,0,4,0,2,6,5] [9] [] t106719 = true := by
  decide +kernel
def t106718 : CertTree := (.branch false t145783 [(2,t145784),(4,t145785),(6,t145786)])
theorem t106718_ok : checkTreeNode 11 72 10 [3,5,0,1,0,4,0,2,7,6] [] [] t106718 = true := by
  dsimp only [t106718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145783_ok,t145784_ok,t145785_ok,t145786_ok]
  decide +kernel
def t67419 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67419_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,8,2,5,4] [] [] t67419 = true := by
  decide +kernel
def t67418 : CertTree := (.conflictDup 3 5 8 10)
theorem t67418_ok : checkTreeNode 11 72 9 [3,0,0,1,8,6,0,2,5,4] [] [] t67418 = true := by
  decide +kernel
def t67417 : CertTree := (.conflictDup 2 4 8 10)
theorem t67417_ok : checkTreeNode 11 72 9 [3,0,8,1,0,6,0,2,5,4] [] [] t67417 = true := by
  decide +kernel
def t67416 : CertTree := (.conflictDup 0 2 7 10)
theorem t67416_ok : checkTreeNode 11 72 9 [3,8,0,1,0,6,0,2,5,4] [] [] t67416 = true := by
  decide +kernel
def t67415 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67415_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,0,2,5,4] [8] [] t67415 = true := by
  decide +kernel
def t67414 : CertTree := (.dual 4 [(1,p 0x44b14a41220c4),(1,p 0x6962948)] [])
theorem t67414_ok : checkTreeNode 11 72 9 [3,6,0,1,0,0,5,2,8,4] [] [] t67414 = true := by
  decide +kernel
def t67413 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67413_ok : checkTreeNode 11 72 9 [3,6,0,1,0,8,5,2,0,4] [] [] t67413 = true := by
  decide +kernel
def t67412 : CertTree := (.conflictDup 0 2 3 5)
theorem t67412_ok : checkTreeNode 11 72 9 [3,6,0,1,8,0,5,2,0,4] [] [] t67412 = true := by
  decide +kernel
def t67411 : CertTree := (.conflictDup 0 2 2 4)
theorem t67411_ok : checkTreeNode 11 72 9 [3,6,8,1,0,0,5,2,0,4] [] [] t67411 = true := by
  decide +kernel
def t67410 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t67410_ok : checkTreeNode 11 72 9 [3,6,0,1,0,0,5,2,0,4] [8] [] t67410 = true := by
  decide +kernel
def t67409 : CertTree := (.conflictDup 0 2 7 9)
theorem t67409_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,0,2,8,4] [] [] t67409 = true := by
  decide +kernel
def t67408 : CertTree := (.conflictDup 0 2 6 8)
theorem t67408_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,8,2,0,4] [] [] t67408 = true := by
  decide +kernel
def t67407 : CertTree := (.dual 10003 [(333,p 0x54a4a0a92730839441c834618830c2),(334,p 0x54a4a0a92730839441c834518828c2),(1333,p 0xa94940839c20c6)] [])
theorem t67407_ok : checkTreeNode 11 72 9 [3,7,0,1,5,8,0,2,0,4] [] [] t67407 = true := by
  decide +kernel
def t67406 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t67406_ok : checkTreeNode 11 72 9 [3,7,8,1,5,0,0,2,0,4] [] [] t67406 = true := by
  decide +kernel
def t67405 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t67405_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,0,2,0,4] [8] [] t67405 = true := by
  decide +kernel
def t67404 : CertTree := (.advance 7 9 t106728)
theorem t67404_ok : checkTreeNode 11 72 9 [3,5,0,1,0,6,0,2,7,4] [] [] t67404 = true := by
  dsimp only [t67404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106728_ok]
  decide +kernel
def t67403 : CertTree := (.branch false t106723 [(2,t106724),(5,t106725),(6,t106726),(8,t106727)])
theorem t67403_ok : checkTreeNode 11 72 9 [3,5,0,1,6,0,0,2,0,4] [] [] t67403 = true := by
  dsimp only [t67403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106723_ok,t106724_ok,t106725_ok,t106726_ok,t106727_ok]
  decide +kernel
def t67402 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67402_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,8,2,4,5] [] [] t67402 = true := by
  decide +kernel
def t67401 : CertTree := (.conflictDup 3 5 8 10)
theorem t67401_ok : checkTreeNode 11 72 9 [3,0,0,1,8,7,0,2,4,5] [] [] t67401 = true := by
  decide +kernel
def t67400 : CertTree := (.conflictDup 2 4 8 10)
theorem t67400_ok : checkTreeNode 11 72 9 [3,0,8,1,0,7,0,2,4,5] [] [] t67400 = true := by
  decide +kernel
def t67399 : CertTree := (.conflictDup 0 2 7 10)
theorem t67399_ok : checkTreeNode 11 72 9 [3,8,0,1,0,7,0,2,4,5] [] [] t67399 = true := by
  decide +kernel
def t67398 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67398_ok : checkTreeNode 11 72 9 [3,0,0,1,0,7,0,2,4,5] [8] [] t67398 = true := by
  decide +kernel
def t67397 : CertTree := (.branch false t106719 [(2,t106720),(4,t106721),(6,t106722)])
theorem t67397_ok : checkTreeNode 11 72 9 [3,7,0,1,0,4,0,2,6,5] [] [] t67397 = true := by
  dsimp only [t67397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106719_ok,t106720_ok,t106721_ok,t106722_ok]
  decide +kernel
def t67396 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67396_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,8,2,5,6] [] [] t67396 = true := by
  decide +kernel
def t67395 : CertTree := (.conflictDup 3 6 7 10)
theorem t67395_ok : checkTreeNode 11 72 9 [3,0,0,1,8,4,0,2,5,6] [] [] t67395 = true := by
  decide +kernel
def t67394 : CertTree := (.dual 10002 [(1250,p 0x1524e61a314818a3122082),(417,p 0x111ce61a314818a3122082)] [])
theorem t67394_ok : checkTreeNode 11 72 9 [3,0,8,1,0,4,0,2,5,6] [] [] t67394 = true := by
  decide +kernel
def t67393 : CertTree := (.conflictDup 0 2 8 10)
theorem t67393_ok : checkTreeNode 11 72 9 [3,8,0,1,0,4,0,2,5,6] [] [] t67393 = true := by
  decide +kernel
def t67392 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67392_ok : checkTreeNode 11 72 9 [3,0,0,1,0,4,0,2,5,6] [8] [] t67392 = true := by
  decide +kernel
def t67391 : CertTree := (.advance 7 9 t106718)
theorem t67391_ok : checkTreeNode 11 72 9 [3,5,0,1,0,4,0,2,7,6] [] [] t67391 = true := by
  dsimp only [t67391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106718_ok]
  decide +kernel
def t35975 : CertTree := (.branch false t67415 [(1,t67416),(2,t67417),(4,t67418),(6,t67419)])
theorem t35975_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,0,2,5,4] [] [] t35975 = true := by
  dsimp only [t35975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67415_ok,t67416_ok,t67417_ok,t67418_ok,t67419_ok]
  decide +kernel
def t35974 : CertTree := (.branch false t67410 [(2,t67411),(4,t67412),(5,t67413),(8,t67414)])
theorem t35974_ok : checkTreeNode 11 72 8 [3,6,0,1,0,0,5,2,0,4] [] [] t35974 = true := by
  dsimp only [t35974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67410_ok,t67411_ok,t67412_ok,t67413_ok,t67414_ok]
  decide +kernel
def t35973 : CertTree := (.conflictDup 5 7 7 10)
theorem t35973_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,7,2,6,4] [] [] t35973 = true := by
  decide +kernel
def t35972 : CertTree := (.conflictDup 4 6 7 10)
theorem t35972_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,0,2,6,4] [] [] t35972 = true := by
  decide +kernel
def t35971 : CertTree := (.conflictDup 2 4 7 9)
theorem t35971_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,0,2,6,4] [] [] t35971 = true := by
  decide +kernel
def t35970 : CertTree := (.conflictDup 0 2 8 10)
theorem t35970_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,0,2,6,4] [] [] t35970 = true := by
  decide +kernel
def t35969 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35969_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,0,2,6,4] [7] [] t35969 = true := by
  decide +kernel
def t35968 : CertTree := (.conflictDup 0 2 7 9)
theorem t35968_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,0,2,7,4] [] [] t35968 = true := by
  decide +kernel
def t35967 : CertTree := (.conflictDup 0 2 6 8)
theorem t35967_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,7,2,0,4] [] [] t35967 = true := by
  decide +kernel
def t35966 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t35966_ok : checkTreeNode 11 72 8 [3,6,0,1,7,5,0,2,0,4] [] [] t35966 = true := by
  decide +kernel
def t35965 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35965_ok : checkTreeNode 11 72 8 [3,6,7,1,0,5,0,2,0,4] [] [] t35965 = true := by
  decide +kernel
def t35964 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35964_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,0,2,0,4] [7] [] t35964 = true := by
  decide +kernel
def t35963 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t35963_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,0,2,7,4] [] [] t35963 = true := by
  decide +kernel
def t35962 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x25290a1082)] [])
theorem t35962_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,7,2,0,4] [] [] t35962 = true := by
  decide +kernel
def t35961 : CertTree := (.dual 80 [(1,p 0xa94941528e614728a39069a3082),(4,p 0xa94941524e610728839069a3082),(10,p 0xa94940839c48a1082)] [])
theorem t35961_ok : checkTreeNode 11 72 8 [3,0,0,1,5,7,0,2,0,4] [] [] t35961 = true := by
  decide +kernel
def t35960 : CertTree := (.dual 10001 [(541,p 0xa949415548314398818c3162882),(405,p 0xa949415447314318818c3162882),(405,p 0x54a4a099a318a18c4122082),(1217,p 0x4a52)] [])
theorem t35960_ok : checkTreeNode 11 72 8 [3,0,7,1,5,0,0,2,0,4] [] [] t35960 = true := by
  decide +kernel
def t35959 : CertTree := (.branch false t67405 [(2,t67406),(5,t67407),(6,t67408),(8,t67409)])
theorem t35959_ok : checkTreeNode 11 72 8 [3,7,0,1,5,0,0,2,0,4] [] [] t35959 = true := by
  dsimp only [t35959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67405_ok,t67406_ok,t67407_ok,t67408_ok,t67409_ok]
  decide +kernel
def t35958 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t35958_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,0,2,0,4] [7] [] t35958 = true := by
  decide +kernel
def t35957 : CertTree := (.advance 0 2 t67404)
theorem t35957_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,0,2,7,4] [] [] t35957 = true := by
  dsimp only [t35957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67404_ok]
  decide +kernel
def t35956 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35956_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,7,2,0,4] [] [] t35956 = true := by
  decide +kernel
def t35955 : CertTree := (.conflictDup 0 2 3 5)
theorem t35955_ok : checkTreeNode 11 72 8 [3,5,0,1,7,6,0,2,0,4] [] [] t35955 = true := by
  decide +kernel
def t35954 : CertTree := (.conflictDup 0 2 2 4)
theorem t35954_ok : checkTreeNode 11 72 8 [3,5,7,1,0,6,0,2,0,4] [] [] t35954 = true := by
  decide +kernel
def t35953 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35953_ok : checkTreeNode 11 72 8 [3,5,0,1,0,6,0,2,0,4] [7] [] t35953 = true := by
  decide +kernel
def t35952 : CertTree := (.advance 0 2 t67403)
theorem t35952_ok : checkTreeNode 11 72 8 [3,5,0,1,6,0,0,2,0,4] [] [] t35952 = true := by
  dsimp only [t35952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67403_ok]
  decide +kernel
def t35951 : CertTree := (.conflictDup 6 8 8 10)
theorem t35951_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,7,2,4,5] [] [] t35951 = true := by
  decide +kernel
def t35950 : CertTree := (.branch false t67398 [(1,t67399),(2,t67400),(4,t67401),(6,t67402)])
theorem t35950_ok : checkTreeNode 11 72 8 [3,0,0,1,0,7,0,2,4,5] [] [] t35950 = true := by
  dsimp only [t35950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67398_ok,t67399_ok,t67400_ok,t67401_ok,t67402_ok]
  decide +kernel
def t35949 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x3c631848a1082)] [])
theorem t35949_ok : checkTreeNode 11 72 8 [3,0,0,1,7,0,0,2,4,5] [] [] t35949 = true := by
  decide +kernel
def t35948 : CertTree := (.dual 10002 [(1667,p 0x2a79a294814a3122082),(1666,p 0x79a294a),(1667,p 0x1a294a),(1667,p 0x318c)] [])
theorem t35948_ok : checkTreeNode 11 72 8 [3,0,7,1,0,0,0,2,4,5] [] [] t35948 = true := by
  decide +kernel
def t35947 : CertTree := (.dual 2 [(1,p 0x44d2c529020c6)] [])
theorem t35947_ok : checkTreeNode 11 72 8 [3,7,0,1,0,0,0,2,4,5] [] [] t35947 = true := by
  decide +kernel
def t35946 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t35946_ok : checkTreeNode 11 72 8 [3,0,0,1,0,0,0,2,4,5] [7] [] t35946 = true := by
  decide +kernel
def t35945 : CertTree := (.conflictDup 5 7 8 10)
theorem t35945_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,7,2,6,5] [] [] t35945 = true := by
  decide +kernel
def t35944 : CertTree := (.conflictDup 4 6 8 10)
theorem t35944_ok : checkTreeNode 11 72 8 [3,0,0,1,7,4,0,2,6,5] [] [] t35944 = true := by
  decide +kernel
def t35943 : CertTree := (.conflictDup 2 4 7 9)
theorem t35943_ok : checkTreeNode 11 72 8 [3,0,7,1,0,4,0,2,6,5] [] [] t35943 = true := by
  decide +kernel
def t35942 : CertTree := (.advance 7 9 t67397)
theorem t35942_ok : checkTreeNode 11 72 8 [3,7,0,1,0,4,0,2,6,5] [] [] t35942 = true := by
  dsimp only [t35942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67397_ok]
  decide +kernel
def t35941 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35941_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,0,2,6,5] [7] [] t35941 = true := by
  decide +kernel
def t35940 : CertTree := (.conflictDup 0 2 7 9)
theorem t35940_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,2,7,5] [] [] t35940 = true := by
  decide +kernel
def t35939 : CertTree := (.conflictDup 0 2 6 8)
theorem t35939_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,7,2,0,5] [] [] t35939 = true := by
  decide +kernel
def t35938 : CertTree := (.dual 40 [(3,p 0x54a4a0a94730839441c834618830c2),(2,p 0xa94940739c20c6),(2,p 0xa4a439ce),(2,p 0x5252)] [])
theorem t35938_ok : checkTreeNode 11 72 8 [3,6,0,1,7,4,0,2,0,5] [] [] t35938 = true := by
  decide +kernel
def t35937 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35937_ok : checkTreeNode 11 72 8 [3,6,7,1,0,4,0,2,0,5] [] [] t35937 = true := by
  decide +kernel
def t35936 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35936_ok : checkTreeNode 11 72 8 [3,6,0,1,0,4,0,2,0,5] [7] [] t35936 = true := by
  decide +kernel
def t35935 : CertTree := (.branch false t67392 [(1,t67393),(2,t67394),(4,t67395),(6,t67396)])
theorem t35935_ok : checkTreeNode 11 72 8 [3,0,0,1,0,4,0,2,5,6] [] [] t35935 = true := by
  dsimp only [t35935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67392_ok,t67393_ok,t67394_ok,t67395_ok,t67396_ok]
  decide +kernel
def t35934 : CertTree := (.advance 0 2 t67391)
theorem t35934_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,0,2,7,6] [] [] t35934 = true := by
  dsimp only [t35934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67391_ok]
  decide +kernel
def t35933 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35933_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,7,2,0,6] [] [] t35933 = true := by
  decide +kernel
def t35932 : CertTree := (.conflictDup 0 2 3 5)
theorem t35932_ok : checkTreeNode 11 72 8 [3,5,0,1,7,4,0,2,0,6] [] [] t35932 = true := by
  decide +kernel
def t35931 : CertTree := (.conflictDup 0 2 2 4)
theorem t35931_ok : checkTreeNode 11 72 8 [3,5,7,1,0,4,0,2,0,6] [] [] t35931 = true := by
  decide +kernel
def t35930 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35930_ok : checkTreeNode 11 72 8 [3,5,0,1,0,4,0,2,0,6] [7] [] t35930 = true := by
  decide +kernel
def t16503 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16503_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,6,2,5,4] [] [] t16503 = true := by
  decide +kernel
def t16502 : CertTree := (.advance 7 9 t35975)
theorem t16502_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,0,2,5,4] [] [] t16502 = true := by
  dsimp only [t16502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35975_ok]
  decide +kernel
def t16501 : CertTree := (.conflictDup 3 5 7 9)
theorem t16501_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,0,2,5,4] [] [] t16501 = true := by
  decide +kernel
def t16500 : CertTree := (.conflictDup 2 4 7 9)
theorem t16500_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,0,2,5,4] [] [] t16500 = true := by
  decide +kernel
def t16499 : CertTree := (.conflictDup 0 2 8 10)
theorem t16499_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,0,2,5,4] [] [] t16499 = true := by
  decide +kernel
def t16498 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t16498_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,0,2,5,4] [6] [] t16498 = true := by
  decide +kernel
def t16497 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16497_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,5,2,6,4] [] [] t16497 = true := by
  decide +kernel
def t16496 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16496_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,5,2,0,4] [] [] t16496 = true := by
  decide +kernel
def t16495 : CertTree := (.conflictDup 3 5 6 8)
theorem t16495_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,5,2,0,4] [] [] t16495 = true := by
  decide +kernel
def t16494 : CertTree := (.conflictDup 2 4 6 8)
theorem t16494_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,5,2,0,4] [] [] t16494 = true := by
  decide +kernel
def t16493 : CertTree := (.advance 6 8 t35974)
theorem t16493_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,5,2,0,4] [] [] t16493 = true := by
  dsimp only [t16493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35974_ok]
  decide +kernel
def t16492 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t16492_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,5,2,0,4] [6] [] t16492 = true := by
  decide +kernel
def t16491 : CertTree := (.branch false t35969 [(1,t35970),(2,t35971),(4,t35972),(6,t35973)])
theorem t16491_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,2,6,4] [] [] t16491 = true := by
  dsimp only [t16491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35969_ok,t35970_ok,t35971_ok,t35972_ok,t35973_ok]
  decide +kernel
def t16490 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16490_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,6,2,0,4] [] [] t16490 = true := by
  decide +kernel
def t16489 : CertTree := (.dual 3333 [(117,p 0xa94941528e612728939069a3082),(146,p 0xa94941524e610728839069a3082),(88,p 0xa94940739c48a1082),(263,p 0x1525280a1082)] [])
theorem t16489_ok : checkTreeNode 11 72 7 [3,0,0,1,6,5,0,2,0,4] [] [] t16489 = true := by
  decide +kernel
def t16488 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16488_ok : checkTreeNode 11 72 7 [3,0,6,1,0,5,0,2,0,4] [] [] t16488 = true := by
  decide +kernel
def t16487 : CertTree := (.branch false t35964 [(2,t35965),(4,t35966),(6,t35967),(8,t35968)])
theorem t16487_ok : checkTreeNode 11 72 7 [3,6,0,1,0,5,0,2,0,4] [] [] t16487 = true := by
  dsimp only [t16487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35964_ok,t35965_ok,t35966_ok,t35967_ok,t35968_ok]
  decide +kernel
def t16486 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16486_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,0,2,0,4] [6] [] t16486 = true := by
  decide +kernel
def t16485 : CertTree := (.branch false t35958 [(1,t35959),(2,t35960),(5,t35961),(6,t35962),(8,t35963)])
theorem t16485_ok : checkTreeNode 11 72 7 [3,0,0,1,5,0,0,2,0,4] [] [] t16485 = true := by
  dsimp only [t16485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35958_ok,t35959_ok,t35960_ok,t35961_ok,t35962_ok,t35963_ok]
  decide +kernel
def t16484 : CertTree := (.conflictDup 0 2 7 9)
theorem t16484_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,0,2,6,4] [] [] t16484 = true := by
  decide +kernel
def t16483 : CertTree := (.conflictDup 0 2 6 8)
theorem t16483_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,6,2,0,4] [] [] t16483 = true := by
  decide +kernel
def t16482 : CertTree := (.branch false t35953 [(2,t35954),(4,t35955),(6,t35956),(8,t35957)])
theorem t16482_ok : checkTreeNode 11 72 7 [3,5,0,1,0,6,0,2,0,4] [] [] t16482 = true := by
  dsimp only [t16482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35953_ok,t35954_ok,t35955_ok,t35956_ok,t35957_ok]
  decide +kernel
def t16481 : CertTree := (.advance 3 5 t35952)
theorem t16481_ok : checkTreeNode 11 72 7 [3,5,0,1,6,0,0,2,0,4] [] [] t16481 = true := by
  dsimp only [t16481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35952_ok]
  decide +kernel
def t16480 : CertTree := (.dual 10000 [(1111,p 0x2a525044f3452902946),(1111,p 0x54a4a089e314a),(1111,p 0x94a479a294a),(2223,p 0x79a294a)] [])
theorem t16480_ok : checkTreeNode 11 72 7 [3,5,6,1,0,0,0,2,0,4] [] [] t16480 = true := by
  decide +kernel
def t16479 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16479_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,0,2,0,4] [6] [] t16479 = true := by
  decide +kernel
def t16478 : CertTree := (.branch false t35946 [(1,t35947),(2,t35948),(4,t35949),(5,t35950),(6,t35951)])
theorem t16478_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,0,2,4,5] [] [] t16478 = true := by
  dsimp only [t16478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35946_ok,t35947_ok,t35948_ok,t35949_ok,t35950_ok,t35951_ok]
  decide +kernel
def t16477 : CertTree := (.branch false t35941 [(1,t35942),(2,t35943),(4,t35944),(6,t35945)])
theorem t16477_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,2,6,5] [] [] t16477 = true := by
  dsimp only [t16477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35941_ok,t35942_ok,t35943_ok,t35944_ok,t35945_ok]
  decide +kernel
def t16476 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16476_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,6,2,0,5] [] [] t16476 = true := by
  decide +kernel
def t16475 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16475_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,0,2,0,5] [] [] t16475 = true := by
  decide +kernel
def t16474 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16474_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,0,2,0,5] [] [] t16474 = true := by
  decide +kernel
def t16473 : CertTree := (.branch false t35936 [(2,t35937),(4,t35938),(6,t35939),(8,t35940)])
theorem t16473_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,0,2,0,5] [] [] t16473 = true := by
  dsimp only [t16473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35936_ok,t35937_ok,t35938_ok,t35939_ok,t35940_ok]
  decide +kernel
def t16472 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16472_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,2,0,5] [6] [] t16472 = true := by
  decide +kernel
def t16471 : CertTree := (.advance 7 9 t35935)
theorem t16471_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,2,5,6] [] [] t16471 = true := by
  dsimp only [t16471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35935_ok]
  decide +kernel
def t16470 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c4472906962882),(2,p 0xa94a48a520528e3c62905922082),(2,p 0x54a524529034529038e1882),(1,p 0x2a529214a50a1082),(9,p 0x5294)] [])
theorem t16470_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,6,2,5,0] [] [] t16470 = true := by
  decide +kernel
def t16469 : CertTree := (.conflictDup 3 5 7 9)
theorem t16469_ok : checkTreeNode 11 72 7 [3,0,0,1,6,4,0,2,5,0] [] [] t16469 = true := by
  decide +kernel
def t16468 : CertTree := (.conflictDup 2 4 7 9)
theorem t16468_ok : checkTreeNode 11 72 7 [3,0,6,1,0,4,0,2,5,0] [] [] t16468 = true := by
  decide +kernel
def t16467 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16467_ok : checkTreeNode 11 72 7 [3,6,0,1,0,4,0,2,5,0] [] [] t16467 = true := by
  decide +kernel
def t16466 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t16466_ok : checkTreeNode 11 72 7 [3,0,0,1,0,4,0,2,5,0] [6] [] t16466 = true := by
  decide +kernel
def t16465 : CertTree := (.branch false t35930 [(2,t35931),(4,t35932),(6,t35933),(8,t35934)])
theorem t16465_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,2,0,6] [] [] t16465 = true := by
  dsimp only [t16465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35930_ok,t35931_ok,t35932_ok,t35933_ok,t35934_ok]
  decide +kernel
def t16464 : CertTree := (.conflictDup 0 2 7 9)
theorem t16464_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,2,6,0] [] [] t16464 = true := by
  decide +kernel
def t16463 : CertTree := (.conflictDup 0 2 6 8)
theorem t16463_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,6,2,0,0] [] [] t16463 = true := by
  decide +kernel
def t16462 : CertTree := (.dual 10002 [(526,p 0x1554a4a0a92730839441c834618830c2),(527,p 0xaaa525054839839ca2c418820c2),(3158,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t16462_ok : checkTreeNode 11 72 7 [3,5,0,1,6,4,0,2,0,0] [] [] t16462 = true := by
  decide +kernel
def t16461 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t16461_ok : checkTreeNode 11 72 7 [3,5,6,1,0,4,0,2,0,0] [] [] t16461 = true := by
  decide +kernel
def t16460 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t16460_ok : checkTreeNode 11 72 7 [3,5,0,1,0,4,0,2,0,0] [6] [] t16460 = true := by
  decide +kernel
def t5768 : CertTree := (.branch false t16498 [(1,t16499),(2,t16500),(4,t16501),(5,t16502),(6,t16503)])
theorem t5768_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,2,5,4] [] [] t5768 = true := by
  dsimp only [t5768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16498_ok,t16499_ok,t16500_ok,t16501_ok,t16502_ok,t16503_ok]
  decide +kernel
def t5767 : CertTree := (.branch false t16492 [(1,t16493),(2,t16494),(4,t16495),(5,t16496),(8,t16497)])
theorem t5767_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,5,2,0,4] [] [] t5767 = true := by
  dsimp only [t5767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16492_ok,t16493_ok,t16494_ok,t16495_ok,t16496_ok,t16497_ok]
  decide +kernel
def t5766 : CertTree := (.branch false t16486 [(1,t16487),(2,t16488),(4,t16489),(6,t16490),(8,t16491)])
theorem t5766_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,0,2,0,4] [] [] t5766 = true := by
  dsimp only [t5766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16486_ok,t16487_ok,t16488_ok,t16489_ok,t16490_ok,t16491_ok]
  decide +kernel
def t5765 : CertTree := (.advance 3 5 t16485)
theorem t5765_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,0,2,0,4] [] [] t5765 = true := by
  dsimp only [t5765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16485_ok]
  decide +kernel
def t5764 : CertTree := (.dual 10002 [(833,p 0x1529282a99a314818a3122082),(834,p 0x1529282689a314814a3122082)] [])
theorem t5764_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,0,2,0,4] [] [] t5764 = true := by
  decide +kernel
def t5763 : CertTree := (.branch false t16479 [(2,t16480),(4,t16481),(5,t16482),(6,t16483),(8,t16484)])
theorem t5763_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,0,2,0,4] [] [] t5763 = true := by
  dsimp only [t5763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16479_ok,t16480_ok,t16481_ok,t16482_ok,t16483_ok,t16484_ok]
  decide +kernel
def t5762 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t5762_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,2,0,4] [5] [] t5762 = true := by
  decide +kernel
def t5761 : CertTree := (.advance 7 9 t16478)
theorem t5761_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,2,4,5] [] [] t5761 = true := by
  dsimp only [t5761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16478_ok]
  decide +kernel
def t5760 : CertTree := (.dual 30 [(1,p 0x2a5292294814a3954472906962882),(2,p 0x2a5292294814a3913c62905922082),(2,p 0x15294914a40f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t5760_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,5,2,4,0] [] [] t5760 = true := by
  decide +kernel
def t5759 : CertTree := (.dual 10001 [(294,p 0x2a529229482a51cc4c929069a2882),(882,p 0x2a529229482649cc3462905922082),(295,p 0xa94a48a52041ce34629048a1082),(1470,p 0xa5281084),(3530,p 0x5294)] [])
theorem t5759_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,0,2,4,0] [] [] t5759 = true := by
  decide +kernel
def t5758 : CertTree := (.conflictDup 3 5 7 9)
theorem t5758_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,0,2,4,0] [] [] t5758 = true := by
  decide +kernel
def t5757 : CertTree := (.conflictDup 2 4 7 9)
theorem t5757_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,0,2,4,0] [] [] t5757 = true := by
  decide +kernel
def t5756 : CertTree := (.dual 10003 [(1429,p 0x2a529229482a99a31482c418820c2),(1428,p 0x54a5246962948),(1429,p 0x5294)] [])
theorem t5756_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,0,2,4,0] [] [] t5756 = true := by
  decide +kernel
def t5755 : CertTree := (.dual 30 [(1,p 0x54a52452905554472906962882),(2,p 0x54a52452905513c62905922082),(2,p 0x54a52452903cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t5755_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,2,4,0] [5] [] t5755 = true := by
  decide +kernel
def t5754 : CertTree := (.branch false t16472 [(1,t16473),(2,t16474),(4,t16475),(6,t16476),(8,t16477)])
theorem t5754_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,2,0,5] [] [] t5754 = true := by
  dsimp only [t5754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16472_ok,t16473_ok,t16474_ok,t16475_ok,t16476_ok,t16477_ok]
  decide +kernel
def t5753 : CertTree := (.branch false t16466 [(1,t16467),(2,t16468),(4,t16469),(6,t16470),(9,t16471)])
theorem t5753_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,2,5,0] [] [] t5753 = true := by
  dsimp only [t5753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16466_ok,t16467_ok,t16468_ok,t16469_ok,t16470_ok,t16471_ok]
  decide +kernel
def t5752 : CertTree := (.dual 10001 [(263,p 0x2aa94940a49c524c4472906962882),(1053,p 0x1554a4a0524e3c62905922082),(789,p 0x2a525214a50a1082),(2895,p 0x5294)] [])
theorem t5752_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,5,2,0,0] [] [] t5752 = true := by
  decide +kernel
def t5751 : CertTree := (.dual 9998 [(816,p 0x2aa94941524e61072883906962882),(102,p 0x2aa94941520e60e72873905962882),(102,p 0x2aa94940839c5962882),(1837,p 0x5494a41084),(1429,p 0x2a4a52)] [])
theorem t5751_ok : checkTreeNode 11 72 6 [3,0,0,1,5,4,0,2,0,0] [] [] t5751 = true := by
  decide +kernel
def t5750 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5750_ok : checkTreeNode 11 72 6 [3,0,5,1,0,4,0,2,0,0] [] [] t5750 = true := by
  decide +kernel
def t5749 : CertTree := (.branch false t16460 [(2,t16461),(4,t16462),(6,t16463),(8,t16464),(9,t16465)])
theorem t5749_ok : checkTreeNode 11 72 6 [3,5,0,1,0,4,0,2,0,0] [] [] t5749 = true := by
  dsimp only [t5749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16460_ok,t16461_ok,t16462_ok,t16463_ok,t16464_ok,t16465_ok]
  decide +kernel
def t5748 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t5748_ok : checkTreeNode 11 72 6 [3,0,0,1,0,4,0,2,0,0] [5] [] t5748 = true := by
  decide +kernel
def t1594 : CertTree := (.dual 30 [(1,p 0xa94a4955554472906962882),(2,p 0xa94a4955513c62905922082),(2,p 0xa94a4953cf34529038e1882),(1,p 0x2a52923cd14a50a1082),(9,p 0x5294)] [])
theorem t1594_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,0,2,0] [4] [] t1594 = true := by
  decide +kernel
def t1569 : CertTree := (.branch false t5762 [(1,t5763),(2,t5764),(4,t5765),(5,t5766),(6,t5767),(8,t5768)])
theorem t1569_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,2,0,4] [] [] t1569 = true := by
  dsimp only [t1569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5762_ok,t5763_ok,t5764_ok,t5765_ok,t5766_ok,t5767_ok,t5768_ok]
  decide +kernel
def t1568 : CertTree := (.branch false t5755 [(1,t5756),(2,t5757),(4,t5758),(5,t5759),(6,t5760),(9,t5761)])
theorem t1568_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,0,2,4,0] [] [] t1568 = true := by
  dsimp only [t1568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5755_ok,t5756_ok,t5757_ok,t5758_ok,t5759_ok,t5760_ok,t5761_ok]
  decide +kernel
def t1567 : CertTree := (.dual 10003 [(490,p 0x55529281493934472905922082),(883,p 0x55529281493913c62905922082),(98,p 0x55529281493912c529048e1882),(588,p 0x2a4a5214a50a1082),(98,p 0x1525290a1082),(3431,p 0x5294)] [])
theorem t1567_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,4,2,0,0] [] [] t1567 = true := by
  decide +kernel
def t1566 : CertTree := (.branch false t5748 [(1,t5749),(2,t5750),(4,t5751),(6,t5752),(8,t5753),(9,t5754)])
theorem t1566_ok : checkTreeNode 11 72 5 [3,0,0,1,0,4,0,2,0,0] [] [] t1566 = true := by
  dsimp only [t1566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5748_ok,t5749_ok,t5750_ok,t5751_ok,t5752_ok,t5753_ok,t5754_ok]
  decide +kernel
end Pure11L72
