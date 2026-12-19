import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228176 : CertTree := (.conflictDup 0 3 6 9)
theorem t228176_ok : checkTreeNode 11 72 16 [5,4,15,1,6,12,14,2,8,3] [] [] t228176 = true := by
  decide +kernel
def t228175 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228175_ok : checkTreeNode 11 72 16 [5,4,0,1,6,12,14,2,8,3] [15] [] t228175 = true := by
  decide +kernel
def t228174 : CertTree := (.conflictDup 1 5 6 10)
theorem t228174_ok : checkTreeNode 11 72 16 [4,5,15,1,6,12,14,2,8,3] [] [] t228174 = true := by
  decide +kernel
def t228173 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228173_ok : checkTreeNode 11 72 16 [4,5,0,1,6,12,14,2,8,3] [15] [] t228173 = true := by
  decide +kernel
def t225177 : CertTree := (.branch false t228175 [(2,t228176)])
theorem t225177_ok : checkTreeNode 11 72 15 [5,4,0,1,6,12,14,2,8,3] [] [] t225177 = true := by
  dsimp only [t225177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228175_ok,t228176_ok]
  decide +kernel
def t225176 : CertTree := (.conflictDup 1 3 4 6)
theorem t225176_ok : checkTreeNode 11 72 15 [5,4,14,1,6,12,0,2,8,3] [] [] t225176 = true := by
  decide +kernel
def t225175 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t225175_ok : checkTreeNode 11 72 15 [5,4,0,1,6,12,0,2,8,3] [14] [] t225175 = true := by
  decide +kernel
def t225174 : CertTree := (.conflictDup 0 3 6 10)
theorem t225174_ok : checkTreeNode 11 72 15 [4,9,11,1,0,6,14,2,5,3] [] [] t225174 = true := by
  decide +kernel
def t225173 : CertTree := (.conflictDup 1 3 4 6)
theorem t225173_ok : checkTreeNode 11 72 15 [4,9,11,1,14,6,0,2,5,3] [] [] t225173 = true := by
  decide +kernel
def t225172 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t225172_ok : checkTreeNode 11 72 15 [4,9,11,1,0,6,0,2,5,3] [14] [] t225172 = true := by
  decide +kernel
def t225171 : CertTree := (.branch false t228173 [(2,t228174)])
theorem t225171_ok : checkTreeNode 11 72 15 [4,5,0,1,6,12,14,2,8,3] [] [] t225171 = true := by
  dsimp only [t225171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228173_ok,t228174_ok]
  decide +kernel
def t225170 : CertTree := (.conflictDup 1 3 3 6)
theorem t225170_ok : checkTreeNode 11 72 15 [4,5,14,1,6,12,0,2,8,3] [] [] t225170 = true := by
  decide +kernel
def t225169 : CertTree := (.dual 7 [(1,p 0x2a41cc2c418820c2)] [])
theorem t225169_ok : checkTreeNode 11 72 15 [4,5,0,1,6,12,0,2,8,3] [14] [] t225169 = true := by
  decide +kernel
def t218795 : CertTree := (.branch false t225175 [(2,t225176),(6,t225177)])
theorem t218795_ok : checkTreeNode 11 72 14 [5,4,0,1,6,12,0,2,8,3] [] [] t218795 = true := by
  dsimp only [t218795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225175_ok,t225176_ok,t225177_ok]
  decide +kernel
def t218794 : CertTree := (.branch false t225172 [(4,t225173),(6,t225174)])
theorem t218794_ok : checkTreeNode 11 72 14 [4,9,11,1,0,6,0,2,5,3] [] [] t218794 = true := by
  dsimp only [t218794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225172_ok,t225173_ok,t225174_ok]
  decide +kernel
def t218793 : CertTree := (.branch false t225169 [(2,t225170),(6,t225171)])
theorem t218793_ok : checkTreeNode 11 72 14 [4,5,0,1,6,12,0,2,8,3] [] [] t218793 = true := by
  dsimp only [t218793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225169_ok,t225170_ok,t225171_ok]
  decide +kernel
def t204784 : CertTree := (.dual 2 [(1,p 0x631820c6),(1,p 0x318c)] [])
theorem t204784_ok : checkTreeNode 11 72 13 [5,4,0,1,6,0,12,2,8,3] [] [] t204784 = true := by
  decide +kernel
def t204783 : CertTree := (.advance 7 10 t218795)
theorem t204783_ok : checkTreeNode 11 72 13 [5,4,0,1,6,12,0,2,8,3] [] [] t204783 = true := by
  dsimp only [t204783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218795_ok]
  decide +kernel
def t204782 : CertTree := (.conflictDup 2 4 7 10)
theorem t204782_ok : checkTreeNode 11 72 13 [5,4,12,1,6,0,0,2,8,3] [] [] t204782 = true := by
  decide +kernel
def t204781 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t204781_ok : checkTreeNode 11 72 13 [5,4,0,1,6,0,0,2,8,3] [12] [] t204781 = true := by
  decide +kernel
def t204780 : CertTree := (.advance 0 2 t218794)
theorem t204780_ok : checkTreeNode 11 72 13 [4,9,11,1,0,6,0,2,5,3] [] [] t204780 = true := by
  dsimp only [t204780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218794_ok]
  decide +kernel
def t204779 : CertTree := (.dual 2 [(1,p 0x631820c6),(1,p 0x318c)] [])
theorem t204779_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,12,2,8,3] [] [] t204779 = true := by
  decide +kernel
def t204778 : CertTree := (.advance 7 10 t218793)
theorem t204778_ok : checkTreeNode 11 72 13 [4,5,0,1,6,12,0,2,8,3] [] [] t204778 = true := by
  dsimp only [t204778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218793_ok]
  decide +kernel
def t204777 : CertTree := (.conflictDup 2 4 7 10)
theorem t204777_ok : checkTreeNode 11 72 13 [4,5,12,1,6,0,0,2,8,3] [] [] t204777 = true := by
  decide +kernel
def t204776 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t204776_ok : checkTreeNode 11 72 13 [4,5,0,1,6,0,0,2,8,3] [12] [] t204776 = true := by
  decide +kernel
def t179589 : CertTree := (.branch false t204781 [(2,t204782),(5,t204783),(6,t204784)])
theorem t179589_ok : checkTreeNode 11 72 12 [5,4,0,1,6,0,0,2,8,3] [] [] t179589 = true := by
  dsimp only [t179589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204781_ok,t204782_ok,t204783_ok,t204784_ok]
  decide +kernel
def t179588 : CertTree := (.conflictDup 0 2 6 8)
theorem t179588_ok : checkTreeNode 11 72 12 [4,9,0,1,0,6,11,2,5,3] [] [] t179588 = true := by
  decide +kernel
def t179587 : CertTree := (.dual 2 [(1,p 0x839c20c6)] [])
theorem t179587_ok : checkTreeNode 11 72 12 [4,9,0,1,11,6,0,2,5,3] [] [] t179587 = true := by
  decide +kernel
def t179586 : CertTree := (.advance 2 4 t204780)
theorem t179586_ok : checkTreeNode 11 72 12 [4,9,11,1,0,6,0,2,5,3] [] [] t179586 = true := by
  dsimp only [t179586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204780_ok]
  decide +kernel
def t179585 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t179585_ok : checkTreeNode 11 72 12 [4,9,0,1,0,6,0,2,5,3] [11] [] t179585 = true := by
  decide +kernel
def t179584 : CertTree := (.branch false t204776 [(2,t204777),(5,t204778),(6,t204779)])
theorem t179584_ok : checkTreeNode 11 72 12 [4,5,0,1,6,0,0,2,8,3] [] [] t179584 = true := by
  dsimp only [t179584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204776_ok,t204777_ok,t204778_ok,t204779_ok]
  decide +kernel
def t145829 : CertTree := (.conflictDup 0 2 6 8)
theorem t145829_ok : checkTreeNode 11 72 11 [5,7,0,1,0,4,10,2,6,3] [] [] t145829 = true := by
  decide +kernel
def t145828 : CertTree := (.conflictDup 3 5 7 10)
theorem t145828_ok : checkTreeNode 11 72 11 [5,7,0,1,10,4,0,2,6,3] [] [] t145828 = true := by
  decide +kernel
def t145827 : CertTree := (.conflictDup 2 4 7 10)
theorem t145827_ok : checkTreeNode 11 72 11 [5,7,10,1,0,4,0,2,6,3] [] [] t145827 = true := by
  decide +kernel
def t145826 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145826_ok : checkTreeNode 11 72 11 [5,7,0,1,0,4,0,2,6,3] [10] [] t145826 = true := by
  decide +kernel
def t145825 : CertTree := (.advance 8 10 t179589)
theorem t145825_ok : checkTreeNode 11 72 11 [5,4,0,1,6,0,0,2,8,3] [] [] t145825 = true := by
  dsimp only [t145825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179589_ok]
  decide +kernel
def t145824 : CertTree := (.branch false t179585 [(2,t179586),(4,t179587),(6,t179588)])
theorem t145824_ok : checkTreeNode 11 72 11 [4,9,0,1,0,6,0,2,5,3] [] [] t145824 = true := by
  dsimp only [t145824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179585_ok,t179586_ok,t179587_ok,t179588_ok]
  decide +kernel
def t145823 : CertTree := (.conflictDup 4 6 8 10)
theorem t145823_ok : checkTreeNode 11 72 11 [4,5,0,1,7,6,0,2,10,3] [] [] t145823 = true := by
  decide +kernel
def t145822 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t145822_ok : checkTreeNode 11 72 11 [4,5,0,1,7,6,10,2,0,3] [] [] t145822 = true := by
  decide +kernel
def t145821 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t145821_ok : checkTreeNode 11 72 11 [4,5,10,1,7,6,0,2,0,3] [] [] t145821 = true := by
  decide +kernel
def t145820 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145820_ok : checkTreeNode 11 72 11 [4,5,0,1,7,6,0,2,0,3] [10] [] t145820 = true := by
  decide +kernel
def t145819 : CertTree := (.advance 8 10 t179584)
theorem t145819_ok : checkTreeNode 11 72 11 [4,5,0,1,6,0,0,2,8,3] [] [] t145819 = true := by
  dsimp only [t145819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179584_ok]
  decide +kernel
def t145818 : CertTree := (.conflictDup 3 6 7 10)
theorem t145818_ok : checkTreeNode 11 72 11 [4,5,0,1,6,8,0,2,10,3] [] [] t145818 = true := by
  decide +kernel
def t145817 : CertTree := (.dual 11 [(1,p 0xa94940a49c524c34618828c2)] [])
theorem t145817_ok : checkTreeNode 11 72 11 [4,5,0,1,6,8,10,2,0,3] [] [] t145817 = true := by
  decide +kernel
def t145816 : CertTree := (.conflictDup 1 3 3 6)
theorem t145816_ok : checkTreeNode 11 72 11 [4,5,10,1,6,8,0,2,0,3] [] [] t145816 = true := by
  decide +kernel
def t145815 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145815_ok : checkTreeNode 11 72 11 [4,5,0,1,6,8,0,2,0,3] [10] [] t145815 = true := by
  decide +kernel
def t106753 : CertTree := (.branch false t145826 [(2,t145827),(4,t145828),(6,t145829)])
theorem t106753_ok : checkTreeNode 11 72 10 [5,7,0,1,0,4,0,2,6,3] [] [] t106753 = true := by
  dsimp only [t106753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145826_ok,t145827_ok,t145828_ok,t145829_ok]
  decide +kernel
def t106752 : CertTree := (.advance 7 9 t145825)
theorem t106752_ok : checkTreeNode 11 72 10 [5,4,0,1,6,0,0,2,8,3] [] [] t106752 = true := by
  dsimp only [t106752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145825_ok]
  decide +kernel
def t106751 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t106751_ok : checkTreeNode 11 72 10 [4,0,0,1,0,6,9,2,5,3] [] [] t106751 = true := by
  decide +kernel
def t106750 : CertTree := (.conflictDup 3 5 7 10)
theorem t106750_ok : checkTreeNode 11 72 10 [4,0,0,1,9,6,0,2,5,3] [] [] t106750 = true := by
  decide +kernel
def t106749 : CertTree := (.conflictDup 2 4 7 10)
theorem t106749_ok : checkTreeNode 11 72 10 [4,0,9,1,0,6,0,2,5,3] [] [] t106749 = true := by
  decide +kernel
def t106748 : CertTree := (.advance 7 10 t145824)
theorem t106748_ok : checkTreeNode 11 72 10 [4,9,0,1,0,6,0,2,5,3] [] [] t106748 = true := by
  dsimp only [t106748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145824_ok]
  decide +kernel
def t106747 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t106747_ok : checkTreeNode 11 72 10 [4,0,0,1,0,6,0,2,5,3] [9] [] t106747 = true := by
  decide +kernel
def t106746 : CertTree := (.branch false t145820 [(2,t145821),(6,t145822),(8,t145823)])
theorem t106746_ok : checkTreeNode 11 72 10 [4,5,0,1,7,6,0,2,0,3] [] [] t106746 = true := by
  dsimp only [t106746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145820_ok,t145821_ok,t145822_ok,t145823_ok]
  decide +kernel
def t106745 : CertTree := (.advance 7 9 t145819)
theorem t106745_ok : checkTreeNode 11 72 10 [4,5,0,1,6,0,0,2,8,3] [] [] t106745 = true := by
  dsimp only [t106745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145819_ok]
  decide +kernel
def t106744 : CertTree := (.branch false t145815 [(2,t145816),(6,t145817),(8,t145818)])
theorem t106744_ok : checkTreeNode 11 72 10 [4,5,0,1,6,8,0,2,0,3] [] [] t106744 = true := by
  dsimp only [t106744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145815_ok,t145816_ok,t145817_ok,t145818_ok]
  decide +kernel
def t67457 : CertTree := (.conflictDup 6 8 8 10)
theorem t67457_ok : checkTreeNode 11 72 9 [6,5,0,1,0,4,8,2,7,3] [] [] t67457 = true := by
  decide +kernel
def t67456 : CertTree := (.conflictDup 4 6 7 10)
theorem t67456_ok : checkTreeNode 11 72 9 [6,5,0,1,8,4,0,2,7,3] [] [] t67456 = true := by
  decide +kernel
def t67455 : CertTree := (.conflictDup 2 4 7 9)
theorem t67455_ok : checkTreeNode 11 72 9 [6,5,8,1,0,4,0,2,7,3] [] [] t67455 = true := by
  decide +kernel
def t67454 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67454_ok : checkTreeNode 11 72 9 [6,5,0,1,0,4,0,2,7,3] [8] [] t67454 = true := by
  decide +kernel
def t67453 : CertTree := (.advance 8 10 t106753)
theorem t67453_ok : checkTreeNode 11 72 9 [5,7,0,1,0,4,0,2,6,3] [] [] t67453 = true := by
  dsimp only [t67453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106753_ok]
  decide +kernel
def t67452 : CertTree := (.conflictDup 6 8 8 10)
theorem t67452_ok : checkTreeNode 11 72 9 [5,6,0,1,0,4,8,2,7,3] [] [] t67452 = true := by
  decide +kernel
def t67451 : CertTree := (.conflictDup 4 6 7 10)
theorem t67451_ok : checkTreeNode 11 72 9 [5,6,0,1,8,4,0,2,7,3] [] [] t67451 = true := by
  decide +kernel
def t67450 : CertTree := (.conflictDup 2 4 7 9)
theorem t67450_ok : checkTreeNode 11 72 9 [5,6,8,1,0,4,0,2,7,3] [] [] t67450 = true := by
  decide +kernel
def t67449 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67449_ok : checkTreeNode 11 72 9 [5,6,0,1,0,4,0,2,7,3] [8] [] t67449 = true := by
  decide +kernel
def t67448 : CertTree := (.advance 0 2 t106752)
theorem t67448_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,0,2,8,3] [] [] t67448 = true := by
  dsimp only [t67448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106752_ok]
  decide +kernel
def t67447 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t67447_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,8,2,0,3] [] [] t67447 = true := by
  decide +kernel
def t67446 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t67446_ok : checkTreeNode 11 72 9 [5,4,0,1,6,8,0,2,0,3] [] [] t67446 = true := by
  decide +kernel
def t67445 : CertTree := (.conflictDup 0 2 2 4)
theorem t67445_ok : checkTreeNode 11 72 9 [5,4,8,1,6,0,0,2,0,3] [] [] t67445 = true := by
  decide +kernel
def t67444 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t67444_ok : checkTreeNode 11 72 9 [5,4,0,1,6,0,0,2,0,3] [8] [] t67444 = true := by
  decide +kernel
def t67443 : CertTree := (.branch false t106747 [(1,t106748),(2,t106749),(4,t106750),(6,t106751)])
theorem t67443_ok : checkTreeNode 11 72 9 [4,0,0,1,0,6,0,2,5,3] [] [] t67443 = true := by
  dsimp only [t67443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106747_ok,t106748_ok,t106749_ok,t106750_ok,t106751_ok]
  decide +kernel
def t67442 : CertTree := (.conflictDup 0 2 8 10)
theorem t67442_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,0,2,8,3] [] [] t67442 = true := by
  decide +kernel
def t67441 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t67441_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,8,2,0,3] [] [] t67441 = true := by
  decide +kernel
def t67440 : CertTree := (.dual 10003 [(333,p 0x54a4a0a92730839441c834618830c2),(334,p 0x54a4a0a92730839441c834518828c2),(1333,p 0xa94940839c20c6)] [])
theorem t67440_ok : checkTreeNode 11 72 9 [4,7,0,1,5,8,0,2,0,3] [] [] t67440 = true := by
  decide +kernel
def t67439 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t67439_ok : checkTreeNode 11 72 9 [4,7,8,1,5,0,0,2,0,3] [] [] t67439 = true := by
  decide +kernel
def t67438 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t67438_ok : checkTreeNode 11 72 9 [4,7,0,1,5,0,0,2,0,3] [8] [] t67438 = true := by
  decide +kernel
def t67437 : CertTree := (.advance 0 2 t106746)
theorem t67437_ok : checkTreeNode 11 72 9 [4,5,0,1,7,6,0,2,0,3] [] [] t67437 = true := by
  dsimp only [t67437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106746_ok]
  decide +kernel
def t67436 : CertTree := (.advance 0 2 t106745)
theorem t67436_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,0,2,8,3] [] [] t67436 = true := by
  dsimp only [t67436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106745_ok]
  decide +kernel
def t67435 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t67435_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,8,2,0,3] [] [] t67435 = true := by
  decide +kernel
def t67434 : CertTree := (.advance 0 2 t106744)
theorem t67434_ok : checkTreeNode 11 72 9 [4,5,0,1,6,8,0,2,0,3] [] [] t67434 = true := by
  dsimp only [t67434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106744_ok]
  decide +kernel
def t67433 : CertTree := (.conflictDup 0 2 2 4)
theorem t67433_ok : checkTreeNode 11 72 9 [4,5,8,1,6,0,0,2,0,3] [] [] t67433 = true := by
  decide +kernel
def t67432 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t67432_ok : checkTreeNode 11 72 9 [4,5,0,1,6,0,0,2,0,3] [8] [] t67432 = true := by
  decide +kernel
def t36062 : CertTree := (.branch false t67454 [(2,t67455),(4,t67456),(6,t67457)])
theorem t36062_ok : checkTreeNode 11 72 8 [6,5,0,1,0,4,0,2,7,3] [] [] t36062 = true := by
  dsimp only [t36062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67454_ok,t67455_ok,t67456_ok,t67457_ok]
  decide +kernel
def t36061 : CertTree := (.conflictDup 0 2 5 7)
theorem t36061_ok : checkTreeNode 11 72 8 [6,5,0,1,0,4,7,2,0,3] [] [] t36061 = true := by
  decide +kernel
def t36060 : CertTree := (.conflictDup 0 2 4 6)
theorem t36060_ok : checkTreeNode 11 72 8 [6,5,0,1,7,4,0,2,0,3] [] [] t36060 = true := by
  decide +kernel
def t36059 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36059_ok : checkTreeNode 11 72 8 [6,5,7,1,0,4,0,2,0,3] [] [] t36059 = true := by
  decide +kernel
def t36058 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36058_ok : checkTreeNode 11 72 8 [6,5,0,1,0,4,0,2,0,3] [7] [] t36058 = true := by
  decide +kernel
def t36057 : CertTree := (.conflictDup 6 8 8 10)
theorem t36057_ok : checkTreeNode 11 72 8 [5,0,0,1,0,4,7,2,6,3] [] [] t36057 = true := by
  decide +kernel
def t36056 : CertTree := (.conflictDup 4 6 7 10)
theorem t36056_ok : checkTreeNode 11 72 8 [5,0,0,1,7,4,0,2,6,3] [] [] t36056 = true := by
  decide +kernel
def t36055 : CertTree := (.conflictDup 2 4 7 9)
theorem t36055_ok : checkTreeNode 11 72 8 [5,0,7,1,0,4,0,2,6,3] [] [] t36055 = true := by
  decide +kernel
def t36054 : CertTree := (.advance 7 9 t67453)
theorem t36054_ok : checkTreeNode 11 72 8 [5,7,0,1,0,4,0,2,6,3] [] [] t36054 = true := by
  dsimp only [t36054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67453_ok]
  decide +kernel
def t36053 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36053_ok : checkTreeNode 11 72 8 [5,0,0,1,0,4,0,2,6,3] [7] [] t36053 = true := by
  decide +kernel
def t36052 : CertTree := (.branch false t67449 [(2,t67450),(4,t67451),(6,t67452)])
theorem t36052_ok : checkTreeNode 11 72 8 [5,6,0,1,0,4,0,2,7,3] [] [] t36052 = true := by
  dsimp only [t36052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67449_ok,t67450_ok,t67451_ok,t67452_ok]
  decide +kernel
def t36051 : CertTree := (.conflictDup 0 2 5 7)
theorem t36051_ok : checkTreeNode 11 72 8 [5,6,0,1,0,4,7,2,0,3] [] [] t36051 = true := by
  decide +kernel
def t36050 : CertTree := (.conflictDup 0 2 4 6)
theorem t36050_ok : checkTreeNode 11 72 8 [5,6,0,1,7,4,0,2,0,3] [] [] t36050 = true := by
  decide +kernel
def t36049 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36049_ok : checkTreeNode 11 72 8 [5,6,7,1,0,4,0,2,0,3] [] [] t36049 = true := by
  decide +kernel
def t36048 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36048_ok : checkTreeNode 11 72 8 [5,6,0,1,0,4,0,2,0,3] [7] [] t36048 = true := by
  decide +kernel
def t36047 : CertTree := (.conflictDup 0 2 8 10)
theorem t36047_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,0,2,7,3] [] [] t36047 = true := by
  decide +kernel
def t36046 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t36046_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,7,2,0,3] [] [] t36046 = true := by
  decide +kernel
def t36045 : CertTree := (.dual 16 [(1,p 0x54a4a0a94730839441c834618830c2),(2,p 0xa94940839c20c6)] [])
theorem t36045_ok : checkTreeNode 11 72 8 [6,4,0,1,7,5,0,2,0,3] [] [] t36045 = true := by
  decide +kernel
def t36044 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36044_ok : checkTreeNode 11 72 8 [6,4,7,1,0,5,0,2,0,3] [] [] t36044 = true := by
  decide +kernel
def t36043 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36043_ok : checkTreeNode 11 72 8 [6,4,0,1,0,5,0,2,0,3] [7] [] t36043 = true := by
  decide +kernel
def t36042 : CertTree := (.conflictDup 0 2 7 9)
theorem t36042_ok : checkTreeNode 11 72 8 [5,4,0,1,0,6,0,2,7,3] [] [] t36042 = true := by
  decide +kernel
def t36041 : CertTree := (.conflictDup 0 2 6 8)
theorem t36041_ok : checkTreeNode 11 72 8 [5,4,0,1,0,6,7,2,0,3] [] [] t36041 = true := by
  decide +kernel
def t36040 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(3334,p 0x4a52)] [])
theorem t36040_ok : checkTreeNode 11 72 8 [5,4,0,1,7,6,0,2,0,3] [] [] t36040 = true := by
  decide +kernel
def t36039 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36039_ok : checkTreeNode 11 72 8 [5,4,7,1,0,6,0,2,0,3] [] [] t36039 = true := by
  decide +kernel
def t36038 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36038_ok : checkTreeNode 11 72 8 [5,4,0,1,0,6,0,2,0,3] [7] [] t36038 = true := by
  decide +kernel
def t36037 : CertTree := (.branch false t67444 [(2,t67445),(5,t67446),(6,t67447),(8,t67448)])
theorem t36037_ok : checkTreeNode 11 72 8 [5,4,0,1,6,0,0,2,0,3] [] [] t36037 = true := by
  dsimp only [t36037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67444_ok,t67445_ok,t67446_ok,t67447_ok,t67448_ok]
  decide +kernel
def t36036 : CertTree := (.advance 8 10 t67443)
theorem t36036_ok : checkTreeNode 11 72 8 [4,0,0,1,0,6,0,2,5,3] [] [] t36036 = true := by
  dsimp only [t36036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67443_ok]
  decide +kernel
def t36035 : CertTree := (.conflictDup 6 8 8 10)
theorem t36035_ok : checkTreeNode 11 72 8 [4,0,0,1,0,5,7,2,6,3] [] [] t36035 = true := by
  decide +kernel
def t36034 : CertTree := (.conflictDup 3 5 7 9)
theorem t36034_ok : checkTreeNode 11 72 8 [4,0,0,1,7,5,0,2,6,3] [] [] t36034 = true := by
  decide +kernel
def t36033 : CertTree := (.conflictDup 2 4 7 9)
theorem t36033_ok : checkTreeNode 11 72 8 [4,0,7,1,0,5,0,2,6,3] [] [] t36033 = true := by
  decide +kernel
def t36032 : CertTree := (.conflictDup 0 2 7 10)
theorem t36032_ok : checkTreeNode 11 72 8 [4,7,0,1,0,5,0,2,6,3] [] [] t36032 = true := by
  decide +kernel
def t36031 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36031_ok : checkTreeNode 11 72 8 [4,0,0,1,0,5,0,2,6,3] [7] [] t36031 = true := by
  decide +kernel
def t36030 : CertTree := (.conflictDup 0 2 8 10)
theorem t36030_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,0,2,7,3] [] [] t36030 = true := by
  decide +kernel
def t36029 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t36029_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,7,2,0,3] [] [] t36029 = true := by
  decide +kernel
def t36028 : CertTree := (.dual 16 [(1,p 0x54a4a0a94730839441c834618830c2),(2,p 0xa94940839c20c6)] [])
theorem t36028_ok : checkTreeNode 11 72 8 [4,6,0,1,7,5,0,2,0,3] [] [] t36028 = true := by
  decide +kernel
def t36027 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36027_ok : checkTreeNode 11 72 8 [4,6,7,1,0,5,0,2,0,3] [] [] t36027 = true := by
  decide +kernel
def t36026 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36026_ok : checkTreeNode 11 72 8 [4,6,0,1,0,5,0,2,0,3] [7] [] t36026 = true := by
  decide +kernel
def t36025 : CertTree := (.dual 4 [(1,p 0x2268c628631048a1082),(1,p 0x44631848a1082)] [])
theorem t36025_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,0,2,7,3] [] [] t36025 = true := by
  decide +kernel
def t36024 : CertTree := (.dual 10000 [(1111,p 0xa94940a49c89062883105962882),(556,p 0x25290a1082)] [])
theorem t36024_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,7,2,0,3] [] [] t36024 = true := by
  decide +kernel
def t36023 : CertTree := (.dual 80 [(1,p 0xa94941528e614728a39069a3082),(4,p 0xa94941524e610728839069a3082),(10,p 0xa94940839c48a1082)] [])
theorem t36023_ok : checkTreeNode 11 72 8 [4,0,0,1,5,7,0,2,0,3] [] [] t36023 = true := by
  decide +kernel
def t36022 : CertTree := (.dual 10001 [(541,p 0xa949415548314398818c3162882),(405,p 0xa949415447314318818c3162882),(405,p 0x54a4a099a318a18c4122082),(1217,p 0x4a52)] [])
theorem t36022_ok : checkTreeNode 11 72 8 [4,0,7,1,5,0,0,2,0,3] [] [] t36022 = true := by
  decide +kernel
def t36021 : CertTree := (.branch false t67438 [(2,t67439),(5,t67440),(6,t67441),(8,t67442)])
theorem t36021_ok : checkTreeNode 11 72 8 [4,7,0,1,5,0,0,2,0,3] [] [] t36021 = true := by
  dsimp only [t36021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67438_ok,t67439_ok,t67440_ok,t67441_ok,t67442_ok]
  decide +kernel
def t36020 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t36020_ok : checkTreeNode 11 72 8 [4,0,0,1,5,0,0,2,0,3] [7] [] t36020 = true := by
  decide +kernel
def t36019 : CertTree := (.conflictDup 0 2 7 9)
theorem t36019_ok : checkTreeNode 11 72 8 [4,5,0,1,0,0,6,2,7,3] [] [] t36019 = true := by
  decide +kernel
def t36018 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t36018_ok : checkTreeNode 11 72 8 [4,5,0,1,0,7,6,2,0,3] [] [] t36018 = true := by
  decide +kernel
def t36017 : CertTree := (.conflictDup 3 5 6 8)
theorem t36017_ok : checkTreeNode 11 72 8 [4,5,0,1,7,0,6,2,0,3] [] [] t36017 = true := by
  decide +kernel
def t36016 : CertTree := (.conflictDup 2 4 6 8)
theorem t36016_ok : checkTreeNode 11 72 8 [4,5,7,1,0,0,6,2,0,3] [] [] t36016 = true := by
  decide +kernel
def t36015 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t36015_ok : checkTreeNode 11 72 8 [4,5,0,1,0,0,6,2,0,3] [7] [] t36015 = true := by
  decide +kernel
def t36014 : CertTree := (.conflictDup 0 2 7 9)
theorem t36014_ok : checkTreeNode 11 72 8 [4,5,0,1,0,6,0,2,7,3] [] [] t36014 = true := by
  decide +kernel
def t36013 : CertTree := (.conflictDup 0 2 6 8)
theorem t36013_ok : checkTreeNode 11 72 8 [4,5,0,1,0,6,7,2,0,3] [] [] t36013 = true := by
  decide +kernel
def t36012 : CertTree := (.advance 3 5 t67437)
theorem t36012_ok : checkTreeNode 11 72 8 [4,5,0,1,7,6,0,2,0,3] [] [] t36012 = true := by
  dsimp only [t36012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67437_ok]
  decide +kernel
def t36011 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t36011_ok : checkTreeNode 11 72 8 [4,5,7,1,0,6,0,2,0,3] [] [] t36011 = true := by
  decide +kernel
def t36010 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t36010_ok : checkTreeNode 11 72 8 [4,5,0,1,0,6,0,2,0,3] [7] [] t36010 = true := by
  decide +kernel
def t36009 : CertTree := (.branch false t67432 [(2,t67433),(5,t67434),(6,t67435),(8,t67436)])
theorem t36009_ok : checkTreeNode 11 72 8 [4,5,0,1,6,0,0,2,0,3] [] [] t36009 = true := by
  dsimp only [t36009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67432_ok,t67433_ok,t67434_ok,t67435_ok,t67436_ok]
  decide +kernel
def t16576 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16576_ok : checkTreeNode 11 72 7 [0,5,0,1,0,4,0,2,6,3] [] [] t16576 = true := by
  decide +kernel
def t16575 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t16575_ok : checkTreeNode 11 72 7 [0,5,0,1,0,4,6,2,0,3] [] [] t16575 = true := by
  decide +kernel
def t16574 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16574_ok : checkTreeNode 11 72 7 [0,5,0,1,6,4,0,2,0,3] [] [] t16574 = true := by
  decide +kernel
def t16573 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16573_ok : checkTreeNode 11 72 7 [0,5,6,1,0,4,0,2,0,3] [] [] t16573 = true := by
  decide +kernel
def t16572 : CertTree := (.branch false t36058 [(2,t36059),(4,t36060),(6,t36061),(8,t36062)])
theorem t16572_ok : checkTreeNode 11 72 7 [6,5,0,1,0,4,0,2,0,3] [] [] t16572 = true := by
  dsimp only [t16572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36058_ok,t36059_ok,t36060_ok,t36061_ok,t36062_ok]
  decide +kernel
def t16571 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16571_ok : checkTreeNode 11 72 7 [0,5,0,1,0,4,0,2,0,3] [6] [] t16571 = true := by
  decide +kernel
def t16570 : CertTree := (.branch false t36053 [(1,t36054),(2,t36055),(4,t36056),(6,t36057)])
theorem t16570_ok : checkTreeNode 11 72 7 [5,0,0,1,0,4,0,2,6,3] [] [] t16570 = true := by
  dsimp only [t16570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36053_ok,t36054_ok,t36055_ok,t36056_ok,t36057_ok]
  decide +kernel
def t16569 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16569_ok : checkTreeNode 11 72 7 [5,0,0,1,0,4,6,2,0,3] [] [] t16569 = true := by
  decide +kernel
def t16568 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16568_ok : checkTreeNode 11 72 7 [5,0,0,1,6,4,0,2,0,3] [] [] t16568 = true := by
  decide +kernel
def t16567 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16567_ok : checkTreeNode 11 72 7 [5,0,6,1,0,4,0,2,0,3] [] [] t16567 = true := by
  decide +kernel
def t16566 : CertTree := (.branch false t36048 [(2,t36049),(4,t36050),(6,t36051),(8,t36052)])
theorem t16566_ok : checkTreeNode 11 72 7 [5,6,0,1,0,4,0,2,0,3] [] [] t16566 = true := by
  dsimp only [t16566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36048_ok,t36049_ok,t36050_ok,t36051_ok,t36052_ok]
  decide +kernel
def t16565 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16565_ok : checkTreeNode 11 72 7 [5,0,0,1,0,4,0,2,0,3] [6] [] t16565 = true := by
  decide +kernel
def t16564 : CertTree := (.dual 4 [(1,p 0x2241cc3462904883105)] [])
theorem t16564_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,0,2,6,3] [] [] t16564 = true := by
  decide +kernel
def t16563 : CertTree := (.dual 10001 [(263,p 0xa94940a49c524c44729068a310b),(1053,p 0x54a4a0524e3c62905883109),(789,p 0x29290a5285),(2895,p 0x3)] [])
theorem t16563_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,6,2,0,3] [] [] t16563 = true := by
  decide +kernel
def t16562 : CertTree := (.dual 9997 [(833,p 0xa94941528e610728839068c310d),(1111,p 0xa929405)] [])
theorem t16562_ok : checkTreeNode 11 72 7 [0,4,0,1,6,5,0,2,0,3] [] [] t16562 = true := by
  decide +kernel
def t16561 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16561_ok : checkTreeNode 11 72 7 [0,4,6,1,0,5,0,2,0,3] [] [] t16561 = true := by
  decide +kernel
def t16560 : CertTree := (.branch false t36043 [(2,t36044),(4,t36045),(6,t36046),(8,t36047)])
theorem t16560_ok : checkTreeNode 11 72 7 [6,4,0,1,0,5,0,2,0,3] [] [] t16560 = true := by
  dsimp only [t16560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36043_ok,t36044_ok,t36045_ok,t36046_ok,t36047_ok]
  decide +kernel
def t16559 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t16559_ok : checkTreeNode 11 72 7 [0,4,0,1,0,5,0,2,0,3] [6] [] t16559 = true := by
  decide +kernel
def t16558 : CertTree := (.conflictDup 0 2 8 10)
theorem t16558_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,0,2,6,3] [] [] t16558 = true := by
  decide +kernel
def t16557 : CertTree := (.dual 10002 [(541,p 0xa94940a49caa241482c518820c2),(810,p 0xa94940a49c89a31482c418820c2),(271,p 0x152528162948)] [])
theorem t16557_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,6,2,0,3] [] [] t16557 = true := by
  decide +kernel
def t16556 : CertTree := (.branch false t36038 [(2,t36039),(4,t36040),(6,t36041),(8,t36042)])
theorem t16556_ok : checkTreeNode 11 72 7 [5,4,0,1,0,6,0,2,0,3] [] [] t16556 = true := by
  dsimp only [t16556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36038_ok,t36039_ok,t36040_ok,t36041_ok,t36042_ok]
  decide +kernel
def t16555 : CertTree := (.advance 3 5 t36037)
theorem t16555_ok : checkTreeNode 11 72 7 [5,4,0,1,6,0,0,2,0,3] [] [] t16555 = true := by
  dsimp only [t16555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36037_ok]
  decide +kernel
def t16554 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t16554_ok : checkTreeNode 11 72 7 [5,4,6,1,0,0,0,2,0,3] [] [] t16554 = true := by
  decide +kernel
def t16553 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16553_ok : checkTreeNode 11 72 7 [5,4,0,1,0,0,0,2,0,3] [6] [] t16553 = true := by
  decide +kernel
def t16552 : CertTree := (.conflictDup 6 8 8 10)
theorem t16552_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,6,2,5,3] [] [] t16552 = true := by
  decide +kernel
def t16551 : CertTree := (.advance 7 9 t36036)
theorem t16551_ok : checkTreeNode 11 72 7 [4,0,0,1,0,6,0,2,5,3] [] [] t16551 = true := by
  dsimp only [t16551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36036_ok]
  decide +kernel
def t16550 : CertTree := (.conflictDup 3 5 7 9)
theorem t16550_ok : checkTreeNode 11 72 7 [4,0,0,1,6,0,0,2,5,3] [] [] t16550 = true := by
  decide +kernel
def t16549 : CertTree := (.conflictDup 2 4 7 9)
theorem t16549_ok : checkTreeNode 11 72 7 [4,0,6,1,0,0,0,2,5,3] [] [] t16549 = true := by
  decide +kernel
def t16548 : CertTree := (.conflictDup 0 2 7 10)
theorem t16548_ok : checkTreeNode 11 72 7 [4,6,0,1,0,0,0,2,5,3] [] [] t16548 = true := by
  decide +kernel
def t16547 : CertTree := (.dual 30 [(1,p 0x5554472906962882),(2,p 0x5513c62905922082),(2,p 0x3cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t16547_ok : checkTreeNode 11 72 7 [4,0,0,1,0,0,0,2,5,3] [6] [] t16547 = true := by
  decide +kernel
def t16546 : CertTree := (.branch false t36031 [(1,t36032),(2,t36033),(4,t36034),(6,t36035)])
theorem t16546_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,0,2,6,3] [] [] t16546 = true := by
  dsimp only [t16546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36031_ok,t36032_ok,t36033_ok,t36034_ok,t36035_ok]
  decide +kernel
def t16545 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16545_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,6,2,0,3] [] [] t16545 = true := by
  decide +kernel
def t16544 : CertTree := (.dual 3333 [(117,p 0xa94941528e612728939069a3082),(146,p 0xa94941524e610728839069a3082),(88,p 0xa94940739c48a1082),(263,p 0x1525280a1082)] [])
theorem t16544_ok : checkTreeNode 11 72 7 [4,0,0,1,6,5,0,2,0,3] [] [] t16544 = true := by
  decide +kernel
def t16543 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16543_ok : checkTreeNode 11 72 7 [4,0,6,1,0,5,0,2,0,3] [] [] t16543 = true := by
  decide +kernel
def t16542 : CertTree := (.branch false t36026 [(2,t36027),(4,t36028),(6,t36029),(8,t36030)])
theorem t16542_ok : checkTreeNode 11 72 7 [4,6,0,1,0,5,0,2,0,3] [] [] t16542 = true := by
  dsimp only [t16542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36026_ok,t36027_ok,t36028_ok,t36029_ok,t36030_ok]
  decide +kernel
def t16541 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16541_ok : checkTreeNode 11 72 7 [4,0,0,1,0,5,0,2,0,3] [6] [] t16541 = true := by
  decide +kernel
def t16540 : CertTree := (.branch false t36020 [(1,t36021),(2,t36022),(5,t36023),(6,t36024),(8,t36025)])
theorem t16540_ok : checkTreeNode 11 72 7 [4,0,0,1,5,0,0,2,0,3] [] [] t16540 = true := by
  dsimp only [t16540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36020_ok,t36021_ok,t36022_ok,t36023_ok,t36024_ok,t36025_ok]
  decide +kernel
def t16539 : CertTree := (.conflictDup 0 2 8 10)
theorem t16539_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,0,2,6,3] [] [] t16539 = true := by
  decide +kernel
def t16538 : CertTree := (.branch false t36015 [(2,t36016),(4,t36017),(5,t36018),(8,t36019)])
theorem t16538_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,6,2,0,3] [] [] t16538 = true := by
  dsimp only [t16538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36015_ok,t36016_ok,t36017_ok,t36018_ok,t36019_ok]
  decide +kernel
def t16537 : CertTree := (.branch false t36010 [(2,t36011),(4,t36012),(6,t36013),(8,t36014)])
theorem t16537_ok : checkTreeNode 11 72 7 [4,5,0,1,0,6,0,2,0,3] [] [] t16537 = true := by
  dsimp only [t16537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36010_ok,t36011_ok,t36012_ok,t36013_ok,t36014_ok]
  decide +kernel
def t16536 : CertTree := (.advance 3 5 t36009)
theorem t16536_ok : checkTreeNode 11 72 7 [4,5,0,1,6,0,0,2,0,3] [] [] t16536 = true := by
  dsimp only [t16536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36009_ok]
  decide +kernel
def t16535 : CertTree := (.dual 4 [(1,p 0x1529282279a2948),(1,p 0x79a294a)] [])
theorem t16535_ok : checkTreeNode 11 72 7 [4,5,6,1,0,0,0,2,0,3] [] [] t16535 = true := by
  decide +kernel
def t16534 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t16534_ok : checkTreeNode 11 72 7 [4,5,0,1,0,0,0,2,0,3] [6] [] t16534 = true := by
  decide +kernel
def t5817 : CertTree := (.dual 10 [(1,p 0x54a39868c520d249),(1,p 0x839c68c5209145),(2,p 0x143)] [])
theorem t5817_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,0,2,5,3] [] [] t5817 = true := by
  decide +kernel
def t5816 : CertTree := (.dual 10001 [(263,p 0x15292814938a49888e520d2cb),(1053,p 0xa94940a49c78c520b249),(789,p 0xa4a4294a145),(2895,p 0x3)] [])
theorem t5816_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,5,2,0,3] [] [] t5816 = true := by
  decide +kernel
def t5815 : CertTree := (.dual 50 [(2,p 0x1529282a51cc24e512720d34b),(1,p 0x1529282a41cc1ce50e720d2cb),(2,p 0x1529282a39cc1ce50e720b2cb),(3,p 0x5252143),(5,p 0x4a52143),(17,p 0x3)] [])
theorem t5815_ok : checkTreeNode 11 72 6 [0,0,0,1,5,4,0,2,0,3] [] [] t5815 = true := by
  decide +kernel
def t5814 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5814_ok : checkTreeNode 11 72 6 [0,0,5,1,0,4,0,2,0,3] [] [] t5814 = true := by
  decide +kernel
def t5813 : CertTree := (.branch false t16571 [(0,t16572),(2,t16573),(4,t16574),(6,t16575),(8,t16576)])
theorem t5813_ok : checkTreeNode 11 72 6 [0,5,0,1,0,4,0,2,0,3] [] [] t5813 = true := by
  dsimp only [t5813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16571_ok,t16572_ok,t16573_ok,t16574_ok,t16575_ok,t16576_ok]
  decide +kernel
def t5812 : CertTree := (.branch false t16565 [(1,t16566),(2,t16567),(4,t16568),(6,t16569),(8,t16570)])
theorem t5812_ok : checkTreeNode 11 72 6 [5,0,0,1,0,4,0,2,0,3] [] [] t5812 = true := by
  dsimp only [t5812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16565_ok,t16566_ok,t16567_ok,t16568_ok,t16569_ok,t16570_ok]
  decide +kernel
def t5811 : CertTree := (.dual 30 [(1,p 0x2a525054a39888e520d2cb),(2,p 0x2a525054839878c520b249),(2,p 0x2a52503c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t5811_ok : checkTreeNode 11 72 6 [0,0,0,1,0,4,0,2,0,3] [5] [] t5811 = true := by
  decide +kernel
def t5810 : CertTree := (.dual 10002 [(1667,p 0x5513462904883109),(1666,p 0x1a58a5205)] [])
theorem t5810_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,0,2,5,3] [] [] t5810 = true := by
  decide +kernel
def t5809 : CertTree := (.dual 100 [(2,p 0x15292814939544829058a3109),(9,p 0x1529281493933c729058a3109),(3,p 0x15292814938f2c52904883105),(1,p 0x5494a058a5205)] [])
theorem t5809_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,5,2,0,3] [] [] t5809 = true := by
  decide +kernel
def t5808 : CertTree := (.branch false t16559 [(0,t16560),(2,t16561),(4,t16562),(6,t16563),(8,t16564)])
theorem t5808_ok : checkTreeNode 11 72 6 [0,4,0,1,0,5,0,2,0,3] [] [] t5808 = true := by
  dsimp only [t5808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16559_ok,t16560_ok,t16561_ok,t16562_ok,t16563_ok,t16564_ok]
  decide +kernel
def t5807 : CertTree := (.dual 20 [(1,p 0x1529282aa90628831068c310b),(1,p 0x1529282a88e628731058a310b),(6,p 0x129483),(4,p 0x3)] [])
theorem t5807_ok : checkTreeNode 11 72 6 [0,4,0,1,5,0,0,2,0,3] [] [] t5807 = true := by
  decide +kernel
def t5806 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a30a510b),(2,p 0xa94941544f18a40a5189),(2,p 0x54a4a079e68a5207),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5806_ok : checkTreeNode 11 72 6 [0,4,5,1,0,0,0,2,0,3] [] [] t5806 = true := by
  decide +kernel
def t5805 : CertTree := (.branch false t16553 [(2,t16554),(4,t16555),(5,t16556),(6,t16557),(8,t16558)])
theorem t5805_ok : checkTreeNode 11 72 6 [5,4,0,1,0,0,0,2,0,3] [] [] t5805 = true := by
  dsimp only [t5805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16553_ok,t16554_ok,t16555_ok,t16556_ok,t16557_ok,t16558_ok]
  decide +kernel
def t5804 : CertTree := (.dual 30 [(1,p 0x2a525055544729068a310b),(2,p 0x2a52505513c62905883109),(2,p 0x2a52503cf3452903863107),(1,p 0x29291e68a5285),(9,p 0x3)] [])
theorem t5804_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,0,2,0,3] [5] [] t5804 = true := by
  decide +kernel
def t5803 : CertTree := (.branch false t16547 [(1,t16548),(2,t16549),(4,t16550),(5,t16551),(6,t16552)])
theorem t5803_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,0,2,5,3] [] [] t5803 = true := by
  dsimp only [t5803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16547_ok,t16548_ok,t16549_ok,t16550_ok,t16551_ok,t16552_ok]
  decide +kernel
def t5802 : CertTree := (.dual 10002 [(312,p 0x1529281493954482905962082),(313,p 0x1529281493934482905962082),(625,p 0x1529281493913462905922082),(313,p 0x15292812938d2c529048a1082)] [])
theorem t5802_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,5,2,0,3] [] [] t5802 = true := by
  decide +kernel
def t5801 : CertTree := (.branch false t16541 [(1,t16542),(2,t16543),(4,t16544),(6,t16545),(8,t16546)])
theorem t5801_ok : checkTreeNode 11 72 6 [4,0,0,1,0,5,0,2,0,3] [] [] t5801 = true := by
  dsimp only [t5801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16541_ok,t16542_ok,t16543_ok,t16544_ok,t16545_ok,t16546_ok]
  decide +kernel
def t5800 : CertTree := (.advance 3 5 t16540)
theorem t5800_ok : checkTreeNode 11 72 6 [4,0,0,1,5,0,0,2,0,3] [] [] t5800 = true := by
  dsimp only [t5800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16540_ok]
  decide +kernel
def t5799 : CertTree := (.dual 10002 [(833,p 0x1529282a99a314818a3122082),(834,p 0x1529282689a314814a3122082)] [])
theorem t5799_ok : checkTreeNode 11 72 6 [4,0,5,1,0,0,0,2,0,3] [] [] t5799 = true := by
  decide +kernel
def t5798 : CertTree := (.branch false t16534 [(2,t16535),(4,t16536),(5,t16537),(6,t16538),(8,t16539)])
theorem t5798_ok : checkTreeNode 11 72 6 [4,5,0,1,0,0,0,2,0,3] [] [] t5798 = true := by
  dsimp only [t5798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16534_ok,t16535_ok,t16536_ok,t16537_ok,t16538_ok,t16539_ok]
  decide +kernel
def t5797 : CertTree := (.dual 30 [(1,p 0x2a52505554472906962882),(2,p 0x2a52505513c62905922082),(2,p 0x2a52503cf34529038e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t5797_ok : checkTreeNode 11 72 6 [4,0,0,1,0,0,0,2,0,3] [5] [] t5797 = true := by
  decide +kernel
def t1593 : CertTree := (.dual 9 [(1,p 0xaa668c520b245),(2,p 0x79a58a5209145),(1,p 0x318c143)] [])
theorem t1593_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,2,4,3] [] [] t1593 = true := by
  decide +kernel
def t1592 : CertTree := (.dual 10000 [(345,p 0x2a525029272a890520b2c9),(1034,p 0x2a525029272278c520b249),(173,p 0x152528162948145)] [])
theorem t1592_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,4,2,0,3] [] [] t1592 = true := by
  decide +kernel
def t1591 : CertTree := (.branch false t5811 [(0,t5812),(1,t5813),(2,t5814),(4,t5815),(6,t5816),(8,t5817)])
theorem t1591_ok : checkTreeNode 11 72 5 [0,0,0,1,0,4,0,2,0,3] [] [] t1591 = true := by
  dsimp only [t1591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5811_ok,t5812_ok,t5813_ok,t5814_ok,t5815_ok,t5816_ok,t5817_ok]
  decide +kernel
def t1590 : CertTree := (.dual 10001 [(761,p 0x2a525055320c510620d2cb),(272,p 0x2a525054d18c50c620b245),(163,p 0x2a525044d18c50c620b245),(108,p 0x2a525044d18c50c6209145),(1957,p 0x4a52143),(3152,p 0x3)] [])
theorem t1590_ok : checkTreeNode 11 72 5 [0,0,0,1,4,0,0,2,0,3] [] [] t1590 = true := by
  decide +kernel
def t1589 : CertTree := (.dual 9999 [(833,p 0x2a52505533c629031462c9),(417,p 0x2a52504d13462903146249),(208,p 0x2a525044f3452902946249),(209,p 0x29291e318c1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t1589_ok : checkTreeNode 11 72 5 [0,0,4,1,0,0,0,2,0,3] [] [] t1589 = true := by
  decide +kernel
def t1588 : CertTree := (.branch false t5804 [(0,t5805),(2,t5806),(4,t5807),(5,t5808),(6,t5809),(8,t5810)])
theorem t1588_ok : checkTreeNode 11 72 5 [0,4,0,1,0,0,0,2,0,3] [] [] t1588 = true := by
  dsimp only [t1588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5804_ok,t5805_ok,t5806_ok,t5807_ok,t5808_ok,t5809_ok,t5810_ok]
  decide +kernel
def t1587 : CertTree := (.branch false t5797 [(1,t5798),(2,t5799),(4,t5800),(5,t5801),(6,t5802),(8,t5803)])
theorem t1587_ok : checkTreeNode 11 72 5 [4,0,0,1,0,0,0,2,0,3] [] [] t1587 = true := by
  dsimp only [t1587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5797_ok,t5798_ok,t5799_ok,t5800_ok,t5801_ok,t5802_ok,t5803_ok]
  decide +kernel
def t1586 : CertTree := (.dual 30 [(1,p 0x54a4a0aaa88e520d2cb),(2,p 0x54a4a0aa278c520b249),(2,p 0x54a4a079e68a52071c7),(1,p 0xa4a479a294a145),(9,p 0x3)] [])
theorem t1586_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,0,2,0,3] [4] [] t1586 = true := by
  decide +kernel
def t302 : CertTree := (.dual 30 [(1,p 0x1529492aaaa88e520d2cb),(2,p 0x1529492aaa278c520b249),(2,p 0x1529492a79e68a52071c7),(1,p 0x54a52479a294a145),(9,p 0x14a503)] [])
theorem t302_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,0,2,0] [3] [] t302 = true := by
  decide +kernel
def t301 : CertTree := (.branch false t1586 [(0,t1587),(1,t1588),(2,t1589),(4,t1590),(5,t1591),(6,t1592),(8,t1593)])
theorem t301_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,0,2,0,3] [] [] t301 = true := by
  dsimp only [t301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1586_ok,t1587_ok,t1588_ok,t1589_ok,t1590_ok,t1591_ok,t1592_ok,t1593_ok]
  decide +kernel
end Pure11L72
