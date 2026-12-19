import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218726 : CertTree := (.conflictDup 0 4 7 10)
theorem t218726_ok : checkTreeNode 11 72 14 [5,6,8,1,0,2,10,13,3,4] [] [] t218726 = true := by
  decide +kernel
def t218725 : CertTree := (.conflictDup 1 4 4 6)
theorem t218725_ok : checkTreeNode 11 72 14 [5,6,8,1,13,2,10,0,3,4] [] [] t218725 = true := by
  decide +kernel
def t218724 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218724_ok : checkTreeNode 11 72 14 [5,6,8,1,0,2,10,0,3,4] [13] [] t218724 = true := by
  decide +kernel
def t204746 : CertTree := (.branch false t218724 [(4,t218725),(7,t218726)])
theorem t204746_ok : checkTreeNode 11 72 13 [5,6,8,1,0,2,10,0,3,4] [] [] t204746 = true := by
  dsimp only [t204746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218724_ok,t218725_ok,t218726_ok]
  decide +kernel
def t179530 : CertTree := (.advance 5 7 t204746)
theorem t179530_ok : checkTreeNode 11 72 12 [5,6,8,1,0,2,10,0,3,4] [] [] t179530 = true := by
  dsimp only [t179530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204746_ok]
  decide +kernel
def t145726 : CertTree := (.dual 10 [(1,p 0x1324e61a3148),(2,p 0xf1ce61a2948)] [])
theorem t145726_ok : checkTreeNode 11 72 11 [5,6,8,1,0,2,0,10,3,4] [] [] t145726 = true := by
  decide +kernel
def t145725 : CertTree := (.advance 0 2 t179530)
theorem t145725_ok : checkTreeNode 11 72 11 [5,6,8,1,0,2,10,0,3,4] [] [] t145725 = true := by
  dsimp only [t145725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179530_ok]
  decide +kernel
def t145724 : CertTree := (.conflictDup 0 2 3 5)
theorem t145724_ok : checkTreeNode 11 72 11 [5,6,8,1,10,2,0,0,3,4] [] [] t145724 = true := by
  decide +kernel
def t145723 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t145723_ok : checkTreeNode 11 72 11 [5,6,8,1,0,2,0,0,3,4] [10] [] t145723 = true := by
  decide +kernel
def t145722 : CertTree := (.dual 16 [(2,p 0x1e31482c418820c2),(1,p 0x34629020c6)] [])
theorem t145722_ok : checkTreeNode 11 72 11 [4,7,0,1,0,2,10,6,3,5] [] [] t145722 = true := by
  decide +kernel
def t145721 : CertTree := (.conflictDup 0 2 3 5)
theorem t145721_ok : checkTreeNode 11 72 11 [4,7,0,1,10,2,0,6,3,5] [] [] t145721 = true := by
  decide +kernel
def t145720 : CertTree := (.conflictDup 0 2 2 4)
theorem t145720_ok : checkTreeNode 11 72 11 [4,7,10,1,0,2,0,6,3,5] [] [] t145720 = true := by
  decide +kernel
def t145719 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145719_ok : checkTreeNode 11 72 11 [4,7,0,1,0,2,0,6,3,5] [10] [] t145719 = true := by
  decide +kernel
def t145718 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145718_ok : checkTreeNode 11 72 11 [4,7,0,1,0,2,10,5,3,6] [] [] t145718 = true := by
  decide +kernel
def t145717 : CertTree := (.conflictDup 0 2 3 5)
theorem t145717_ok : checkTreeNode 11 72 11 [4,7,0,1,10,2,0,5,3,6] [] [] t145717 = true := by
  decide +kernel
def t145716 : CertTree := (.conflictDup 0 2 2 4)
theorem t145716_ok : checkTreeNode 11 72 11 [4,7,10,1,0,2,0,5,3,6] [] [] t145716 = true := by
  decide +kernel
def t145715 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t145715_ok : checkTreeNode 11 72 11 [4,7,0,1,0,2,0,5,3,6] [10] [] t145715 = true := by
  decide +kernel
def t106637 : CertTree := (.branch false t145723 [(4,t145724),(6,t145725),(7,t145726)])
theorem t106637_ok : checkTreeNode 11 72 10 [5,6,8,1,0,2,0,0,3,4] [] [] t106637 = true := by
  dsimp only [t106637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145723_ok,t145724_ok,t145725_ok,t145726_ok]
  decide +kernel
def t106636 : CertTree := (.branch false t145719 [(2,t145720),(4,t145721),(6,t145722)])
theorem t106636_ok : checkTreeNode 11 72 10 [4,7,0,1,0,2,0,6,3,5] [] [] t106636 = true := by
  dsimp only [t106636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145719_ok,t145720_ok,t145721_ok,t145722_ok]
  decide +kernel
def t106635 : CertTree := (.branch false t145715 [(2,t145716),(4,t145717),(6,t145718)])
theorem t106635_ok : checkTreeNode 11 72 10 [4,7,0,1,0,2,0,5,3,6] [] [] t106635 = true := by
  dsimp only [t106635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145715_ok,t145716_ok,t145717_ok,t145718_ok]
  decide +kernel
def t67303 : CertTree := (.conflictDup 0 2 7 9)
theorem t67303_ok : checkTreeNode 11 72 9 [6,5,0,1,0,2,0,8,3,4] [] [] t67303 = true := by
  decide +kernel
def t67302 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39483c718838c2),(952,p 0x2a520e29061e394834418820c2)] [])
theorem t67302_ok : checkTreeNode 11 72 9 [6,5,0,1,0,2,8,0,3,4] [] [] t67302 = true := by
  decide +kernel
def t67301 : CertTree := (.conflictDup 0 2 3 6)
theorem t67301_ok : checkTreeNode 11 72 9 [6,5,0,1,8,2,0,0,3,4] [] [] t67301 = true := by
  decide +kernel
def t67300 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148),(1,p 0x39ce)] [])
theorem t67300_ok : checkTreeNode 11 72 9 [6,5,8,1,0,2,0,0,3,4] [] [] t67300 = true := by
  decide +kernel
def t67299 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67299_ok : checkTreeNode 11 72 9 [6,5,0,1,0,2,0,0,3,4] [8] [] t67299 = true := by
  decide +kernel
def t67298 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t67298_ok : checkTreeNode 11 72 9 [5,0,0,1,0,2,8,6,3,4] [] [] t67298 = true := by
  decide +kernel
def t67297 : CertTree := (.conflictDup 3 5 7 9)
theorem t67297_ok : checkTreeNode 11 72 9 [5,0,0,1,8,2,0,6,3,4] [] [] t67297 = true := by
  decide +kernel
def t67296 : CertTree := (.conflictDup 2 4 7 9)
theorem t67296_ok : checkTreeNode 11 72 9 [5,0,8,1,0,2,0,6,3,4] [] [] t67296 = true := by
  decide +kernel
def t67295 : CertTree := (.conflictDup 0 2 7 10)
theorem t67295_ok : checkTreeNode 11 72 9 [5,8,0,1,0,2,0,6,3,4] [] [] t67295 = true := by
  decide +kernel
def t67294 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t67294_ok : checkTreeNode 11 72 9 [5,0,0,1,0,2,0,6,3,4] [8] [] t67294 = true := by
  decide +kernel
def t67293 : CertTree := (.conflictDup 0 2 7 9)
theorem t67293_ok : checkTreeNode 11 72 9 [5,6,0,1,0,2,0,8,3,4] [] [] t67293 = true := by
  decide +kernel
def t67292 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t67292_ok : checkTreeNode 11 72 9 [5,6,0,1,0,2,8,0,3,4] [] [] t67292 = true := by
  decide +kernel
def t67291 : CertTree := (.conflictDup 0 2 3 6)
theorem t67291_ok : checkTreeNode 11 72 9 [5,6,0,1,8,2,0,0,3,4] [] [] t67291 = true := by
  decide +kernel
def t67290 : CertTree := (.advance 2 4 t106637)
theorem t67290_ok : checkTreeNode 11 72 9 [5,6,8,1,0,2,0,0,3,4] [] [] t67290 = true := by
  dsimp only [t67290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106637_ok]
  decide +kernel
def t67289 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67289_ok : checkTreeNode 11 72 9 [5,6,0,1,0,2,0,0,3,4] [8] [] t67289 = true := by
  decide +kernel
def t67288 : CertTree := (.advance 7 9 t106636)
theorem t67288_ok : checkTreeNode 11 72 9 [4,7,0,1,0,2,0,6,3,5] [] [] t67288 = true := by
  dsimp only [t67288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106636_ok]
  decide +kernel
def t67287 : CertTree := (.advance 8 10 t106635)
theorem t67287_ok : checkTreeNode 11 72 9 [4,7,0,1,0,2,0,5,3,6] [] [] t67287 = true := by
  dsimp only [t67287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106635_ok]
  decide +kernel
def t67286 : CertTree := (.conflictDup 5 7 8 10)
theorem t67286_ok : checkTreeNode 11 72 9 [5,7,0,1,0,2,8,3,6,4] [] [] t67286 = true := by
  decide +kernel
def t67285 : CertTree := (.conflictDup 4 6 8 10)
theorem t67285_ok : checkTreeNode 11 72 9 [5,7,0,1,8,2,0,3,6,4] [] [] t67285 = true := by
  decide +kernel
def t67284 : CertTree := (.conflictDup 2 4 7 9)
theorem t67284_ok : checkTreeNode 11 72 9 [5,7,8,1,0,2,0,3,6,4] [] [] t67284 = true := by
  decide +kernel
def t67283 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t67283_ok : checkTreeNode 11 72 9 [5,7,0,1,0,2,0,3,6,4] [8] [] t67283 = true := by
  decide +kernel
def t35808 : CertTree := (.branch false t67299 [(2,t67300),(4,t67301),(6,t67302),(7,t67303)])
theorem t35808_ok : checkTreeNode 11 72 8 [6,5,0,1,0,2,0,0,3,4] [] [] t35808 = true := by
  dsimp only [t35808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67299_ok,t67300_ok,t67301_ok,t67302_ok,t67303_ok]
  decide +kernel
def t35807 : CertTree := (.branch false t67294 [(1,t67295),(2,t67296),(4,t67297),(6,t67298)])
theorem t35807_ok : checkTreeNode 11 72 8 [5,0,0,1,0,2,0,6,3,4] [] [] t35807 = true := by
  dsimp only [t35807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67294_ok,t67295_ok,t67296_ok,t67297_ok,t67298_ok]
  decide +kernel
def t35806 : CertTree := (.branch false t67289 [(2,t67290),(4,t67291),(6,t67292),(7,t67293)])
theorem t35806_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,0,0,3,4] [] [] t35806 = true := by
  dsimp only [t35806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67289_ok,t67290_ok,t67291_ok,t67292_ok,t67293_ok]
  decide +kernel
def t35805 : CertTree := (.conflictDup 0 2 7 9)
theorem t35805_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,0,7,3,5] [] [] t35805 = true := by
  decide +kernel
def t35804 : CertTree := (.dual 10000 [(278,p 0x2a520e29061e39483c618828c2),(833,p 0x2a520e29061e394834418820c2)] [])
theorem t35804_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,7,0,3,5] [] [] t35804 = true := by
  decide +kernel
def t35803 : CertTree := (.conflictDup 3 5 8 10)
theorem t35803_ok : checkTreeNode 11 72 8 [6,4,0,1,7,2,0,0,3,5] [] [] t35803 = true := by
  decide +kernel
def t35802 : CertTree := (.conflictDup 2 4 8 10)
theorem t35802_ok : checkTreeNode 11 72 8 [6,4,7,1,0,2,0,0,3,5] [] [] t35802 = true := by
  decide +kernel
def t35801 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35801_ok : checkTreeNode 11 72 8 [6,4,0,1,0,2,0,0,3,5] [7] [] t35801 = true := by
  decide +kernel
def t35800 : CertTree := (.conflictDup 5 7 7 9)
theorem t35800_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,7,6,3,5] [] [] t35800 = true := by
  decide +kernel
def t35799 : CertTree := (.conflictDup 3 5 8 10)
theorem t35799_ok : checkTreeNode 11 72 8 [4,0,0,1,7,2,0,6,3,5] [] [] t35799 = true := by
  decide +kernel
def t35798 : CertTree := (.conflictDup 2 4 8 10)
theorem t35798_ok : checkTreeNode 11 72 8 [4,0,7,1,0,2,0,6,3,5] [] [] t35798 = true := by
  decide +kernel
def t35797 : CertTree := (.advance 8 10 t67288)
theorem t35797_ok : checkTreeNode 11 72 8 [4,7,0,1,0,2,0,6,3,5] [] [] t35797 = true := by
  dsimp only [t35797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67288_ok]
  decide +kernel
def t35796 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35796_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,0,6,3,5] [7] [] t35796 = true := by
  decide +kernel
def t35795 : CertTree := (.conflictDup 0 2 7 9)
theorem t35795_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,7,3,5] [] [] t35795 = true := by
  decide +kernel
def t35794 : CertTree := (.dual 10000 [(278,p 0x2a520e29061e39483c618828c2),(833,p 0x2a520e29061e394834418820c2)] [])
theorem t35794_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,7,0,3,5] [] [] t35794 = true := by
  decide +kernel
def t35793 : CertTree := (.conflictDup 3 5 8 10)
theorem t35793_ok : checkTreeNode 11 72 8 [4,6,0,1,7,2,0,0,3,5] [] [] t35793 = true := by
  decide +kernel
def t35792 : CertTree := (.conflictDup 2 4 8 10)
theorem t35792_ok : checkTreeNode 11 72 8 [4,6,7,1,0,2,0,0,3,5] [] [] t35792 = true := by
  decide +kernel
def t35791 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t35791_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,0,3,5] [7] [] t35791 = true := by
  decide +kernel
def t35790 : CertTree := (.conflictDup 5 7 8 10)
theorem t35790_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,7,5,3,6] [] [] t35790 = true := by
  decide +kernel
def t35789 : CertTree := (.conflictDup 4 6 8 10)
theorem t35789_ok : checkTreeNode 11 72 8 [4,0,0,1,7,2,0,5,3,6] [] [] t35789 = true := by
  decide +kernel
def t35788 : CertTree := (.conflictDup 2 4 7 9)
theorem t35788_ok : checkTreeNode 11 72 8 [4,0,7,1,0,2,0,5,3,6] [] [] t35788 = true := by
  decide +kernel
def t35787 : CertTree := (.advance 7 9 t67287)
theorem t35787_ok : checkTreeNode 11 72 8 [4,7,0,1,0,2,0,5,3,6] [] [] t35787 = true := by
  dsimp only [t35787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67287_ok]
  decide +kernel
def t35786 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35786_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,0,5,3,6] [7] [] t35786 = true := by
  decide +kernel
def t35785 : CertTree := (.conflictDup 6 8 8 10)
theorem t35785_ok : checkTreeNode 11 72 8 [5,0,0,1,0,2,7,3,6,4] [] [] t35785 = true := by
  decide +kernel
def t35784 : CertTree := (.conflictDup 3 6 8 10)
theorem t35784_ok : checkTreeNode 11 72 8 [5,0,0,1,7,2,0,3,6,4] [] [] t35784 = true := by
  decide +kernel
def t35783 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35783_ok : checkTreeNode 11 72 8 [5,0,7,1,0,2,0,3,6,4] [] [] t35783 = true := by
  decide +kernel
def t35782 : CertTree := (.branch false t67283 [(2,t67284),(4,t67285),(6,t67286)])
theorem t35782_ok : checkTreeNode 11 72 8 [5,7,0,1,0,2,0,3,6,4] [] [] t35782 = true := by
  dsimp only [t35782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67283_ok,t67284_ok,t67285_ok,t67286_ok]
  decide +kernel
def t35781 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35781_ok : checkTreeNode 11 72 8 [5,0,0,1,0,2,0,3,6,4] [7] [] t35781 = true := by
  decide +kernel
def t35780 : CertTree := (.conflictDup 0 2 8 10)
theorem t35780_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,0,3,7,4] [] [] t35780 = true := by
  decide +kernel
def t35779 : CertTree := (.dual 20 [(1,p 0x54a4a0524e292622414834418820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t35779_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,7,3,0,4] [] [] t35779 = true := by
  decide +kernel
def t35778 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t35778_ok : checkTreeNode 11 72 8 [5,6,0,1,7,2,0,3,0,4] [] [] t35778 = true := by
  decide +kernel
def t35777 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35777_ok : checkTreeNode 11 72 8 [5,6,7,1,0,2,0,3,0,4] [] [] t35777 = true := by
  decide +kernel
def t35776 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35776_ok : checkTreeNode 11 72 8 [5,6,0,1,0,2,0,3,0,4] [7] [] t35776 = true := by
  decide +kernel
def t35775 : CertTree := (.conflictDup 5 7 7 9)
theorem t35775_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,7,3,6,5] [] [] t35775 = true := by
  decide +kernel
def t35774 : CertTree := (.conflictDup 4 6 7 9)
theorem t35774_ok : checkTreeNode 11 72 8 [4,0,0,1,7,2,0,3,6,5] [] [] t35774 = true := by
  decide +kernel
def t35773 : CertTree := (.dual 10002 [(833,p 0x1524e61a314818a3122082),(834,p 0x1320e61a314818a3122082)] [])
theorem t35773_ok : checkTreeNode 11 72 8 [4,0,7,1,0,2,0,3,6,5] [] [] t35773 = true := by
  decide +kernel
def t35772 : CertTree := (.conflictDup 0 2 8 10)
theorem t35772_ok : checkTreeNode 11 72 8 [4,7,0,1,0,2,0,3,6,5] [] [] t35772 = true := by
  decide +kernel
def t35771 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t35771_ok : checkTreeNode 11 72 8 [4,0,0,1,0,2,0,3,6,5] [7] [] t35771 = true := by
  decide +kernel
def t35770 : CertTree := (.conflictDup 0 2 7 9)
theorem t35770_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,3,7,5] [] [] t35770 = true := by
  decide +kernel
def t35769 : CertTree := (.conflictDup 0 2 6 8)
theorem t35769_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,7,3,0,5] [] [] t35769 = true := by
  decide +kernel
def t35768 : CertTree := (.conflictDup 0 2 3 6)
theorem t35768_ok : checkTreeNode 11 72 8 [4,6,0,1,7,2,0,3,0,5] [] [] t35768 = true := by
  decide +kernel
def t35767 : CertTree := (.dual 10002 [(833,p 0x1529282a49cc3462903146),(834,p 0x1529282641cc3462903146)] [])
theorem t35767_ok : checkTreeNode 11 72 8 [4,6,7,1,0,2,0,3,0,5] [] [] t35767 = true := by
  decide +kernel
def t35766 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35766_ok : checkTreeNode 11 72 8 [4,6,0,1,0,2,0,3,0,5] [7] [] t35766 = true := by
  decide +kernel
def t16315 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(2,p 0x3)] [])
theorem t16315_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,0,6,3,4] [] [] t16315 = true := by
  decide +kernel
def t16314 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109)] [])
theorem t16314_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,6,0,3,4] [] [] t16314 = true := by
  decide +kernel
def t16313 : CertTree := (.conflictDup 3 5 8 10)
theorem t16313_ok : checkTreeNode 11 72 7 [0,5,0,1,6,2,0,0,3,4] [] [] t16313 = true := by
  decide +kernel
def t16312 : CertTree := (.conflictDup 2 4 8 10)
theorem t16312_ok : checkTreeNode 11 72 7 [0,5,6,1,0,2,0,0,3,4] [] [] t16312 = true := by
  decide +kernel
def t16311 : CertTree := (.advance 8 10 t35808)
theorem t16311_ok : checkTreeNode 11 72 7 [6,5,0,1,0,2,0,0,3,4] [] [] t16311 = true := by
  dsimp only [t16311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35808_ok]
  decide +kernel
def t16310 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16310_ok : checkTreeNode 11 72 7 [0,5,0,1,0,2,0,0,3,4] [6] [] t16310 = true := by
  decide +kernel
def t16309 : CertTree := (.advance 8 10 t35807)
theorem t16309_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,6,3,4] [] [] t16309 = true := by
  dsimp only [t16309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35807_ok]
  decide +kernel
def t16308 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16308_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,6,0,3,4] [] [] t16308 = true := by
  decide +kernel
def t16307 : CertTree := (.conflictDup 3 5 8 10)
theorem t16307_ok : checkTreeNode 11 72 7 [5,0,0,1,6,2,0,0,3,4] [] [] t16307 = true := by
  decide +kernel
def t16306 : CertTree := (.conflictDup 2 4 8 10)
theorem t16306_ok : checkTreeNode 11 72 7 [5,0,6,1,0,2,0,0,3,4] [] [] t16306 = true := by
  decide +kernel
def t16305 : CertTree := (.advance 8 10 t35806)
theorem t16305_ok : checkTreeNode 11 72 7 [5,6,0,1,0,2,0,0,3,4] [] [] t16305 = true := by
  dsimp only [t16305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35806_ok]
  decide +kernel
def t16304 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16304_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,0,3,4] [6] [] t16304 = true := by
  decide +kernel
def t16303 : CertTree := (.dual 4 [(1,p 0x2639cc3462904883105),(2,p 0x3)] [])
theorem t16303_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,0,6,3,5] [] [] t16303 = true := by
  decide +kernel
def t16302 : CertTree := (.conflictDup 5 7 8 10)
theorem t16302_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,6,0,3,5] [] [] t16302 = true := by
  decide +kernel
def t16301 : CertTree := (.conflictDup 4 6 8 10)
theorem t16301_ok : checkTreeNode 11 72 7 [0,4,0,1,6,2,0,0,3,5] [] [] t16301 = true := by
  decide +kernel
def t16300 : CertTree := (.dual 30 [(1,p 0x55528e622394818a30a510b),(2,p 0x2aa90730f18a40a5189),(2,p 0x153c739868a5207),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16300_ok : checkTreeNode 11 72 7 [0,4,6,1,0,2,0,0,3,5] [] [] t16300 = true := by
  decide +kernel
def t16299 : CertTree := (.branch false t35801 [(2,t35802),(4,t35803),(6,t35804),(7,t35805)])
theorem t16299_ok : checkTreeNode 11 72 7 [6,4,0,1,0,2,0,0,3,5] [] [] t16299 = true := by
  dsimp only [t16299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35801_ok,t35802_ok,t35803_ok,t35804_ok,t35805_ok]
  decide +kernel
def t16298 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t16298_ok : checkTreeNode 11 72 7 [0,4,0,1,0,2,0,0,3,5] [6] [] t16298 = true := by
  decide +kernel
def t16297 : CertTree := (.conflictDup 0 2 8 10)
theorem t16297_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,0,0,3,6] [] [] t16297 = true := by
  decide +kernel
def t16296 : CertTree := (.conflictDup 0 2 7 9)
theorem t16296_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,0,6,3,0] [] [] t16296 = true := by
  decide +kernel
def t16295 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16295_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,6,0,3,0] [] [] t16295 = true := by
  decide +kernel
def t16294 : CertTree := (.conflictDup 0 2 3 6)
theorem t16294_ok : checkTreeNode 11 72 7 [5,4,0,1,6,2,0,0,3,0] [] [] t16294 = true := by
  decide +kernel
def t16293 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16293_ok : checkTreeNode 11 72 7 [5,4,6,1,0,2,0,0,3,0] [] [] t16293 = true := by
  decide +kernel
def t16292 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16292_ok : checkTreeNode 11 72 7 [5,4,0,1,0,2,0,0,3,0] [6] [] t16292 = true := by
  decide +kernel
def t16291 : CertTree := (.branch false t35796 [(1,t35797),(2,t35798),(4,t35799),(6,t35800)])
theorem t16291_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,6,3,5] [] [] t16291 = true := by
  dsimp only [t16291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35796_ok,t35797_ok,t35798_ok,t35799_ok,t35800_ok]
  decide +kernel
def t16290 : CertTree := (.conflictDup 5 7 8 10)
theorem t16290_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,6,0,3,5] [] [] t16290 = true := by
  decide +kernel
def t16289 : CertTree := (.conflictDup 4 6 8 10)
theorem t16289_ok : checkTreeNode 11 72 7 [4,0,0,1,6,2,0,0,3,5] [] [] t16289 = true := by
  decide +kernel
def t16288 : CertTree := (.dual 10000 [(385,p 0x55324e61e394818a3122082),(769,p 0x55324e61a314818a3122082),(384,p 0x55120e61a314818a3122082),(770,p 0x739c1084)] [])
theorem t16288_ok : checkTreeNode 11 72 7 [4,0,6,1,0,2,0,0,3,5] [] [] t16288 = true := by
  decide +kernel
def t16287 : CertTree := (.branch false t35791 [(2,t35792),(4,t35793),(6,t35794),(7,t35795)])
theorem t16287_ok : checkTreeNode 11 72 7 [4,6,0,1,0,2,0,0,3,5] [] [] t16287 = true := by
  dsimp only [t16287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35791_ok,t35792_ok,t35793_ok,t35794_ok,t35795_ok]
  decide +kernel
def t16286 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16286_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,0,3,5] [6] [] t16286 = true := by
  decide +kernel
def t16285 : CertTree := (.branch false t35786 [(1,t35787),(2,t35788),(4,t35789),(6,t35790)])
theorem t16285_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,5,3,6] [] [] t16285 = true := by
  dsimp only [t16285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35786_ok,t35787_ok,t35788_ok,t35789_ok,t35790_ok]
  decide +kernel
def t16284 : CertTree := (.conflictDup 5 7 7 9)
theorem t16284_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,6,5,3,0] [] [] t16284 = true := by
  decide +kernel
def t16283 : CertTree := (.conflictDup 4 6 7 9)
theorem t16283_ok : checkTreeNode 11 72 7 [4,0,0,1,6,2,0,5,3,0] [] [] t16283 = true := by
  decide +kernel
def t16282 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394818a3162882),(2,p 0x15294914a41520e61e314814a3122082),(2,p 0xa94a48a52078e730d14a40e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t16282_ok : checkTreeNode 11 72 7 [4,0,6,1,0,2,0,5,3,0] [] [] t16282 = true := by
  decide +kernel
def t16281 : CertTree := (.dual 10004 [(244,p 0x15294914a41528e626494834618830c2),(244,p 0x15294914a41528e622414834618828c2),(732,p 0x15294914a41320e61a314824418820c2),(5365,p 0x5294)] [])
theorem t16281_ok : checkTreeNode 11 72 7 [4,6,0,1,0,2,0,5,3,0] [] [] t16281 = true := by
  decide +kernel
def t16280 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc4472906962882),(2,p 0x2a529229482a41cc3c62905922082),(2,p 0x2a529229481e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t16280_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,5,3,0] [6] [] t16280 = true := by
  decide +kernel
def t16279 : CertTree := (.conflictDup 0 2 8 10)
theorem t16279_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,0,0,3,6] [] [] t16279 = true := by
  decide +kernel
def t16278 : CertTree := (.conflictDup 0 2 7 9)
theorem t16278_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,0,6,3,0] [] [] t16278 = true := by
  decide +kernel
def t16277 : CertTree := (.dual 9998 [(667,p 0x1529492a520e25061e394834418820c2),(666,p 0x1529492a4a0e25061e39482c418820c2)] [])
theorem t16277_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,6,0,3,0] [] [] t16277 = true := by
  decide +kernel
def t16276 : CertTree := (.conflictDup 0 2 3 6)
theorem t16276_ok : checkTreeNode 11 72 7 [4,5,0,1,6,2,0,0,3,0] [] [] t16276 = true := by
  decide +kernel
def t16275 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16275_ok : checkTreeNode 11 72 7 [4,5,6,1,0,2,0,0,3,0] [] [] t16275 = true := by
  decide +kernel
def t16274 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t16274_ok : checkTreeNode 11 72 7 [4,5,0,1,0,2,0,0,3,0] [6] [] t16274 = true := by
  decide +kernel
def t16273 : CertTree := (.branch false t35781 [(1,t35782),(2,t35783),(4,t35784),(6,t35785)])
theorem t16273_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,3,6,4] [] [] t16273 = true := by
  dsimp only [t16273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35781_ok,t35782_ok,t35783_ok,t35784_ok,t35785_ok]
  decide +kernel
def t16272 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16272_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,6,3,0,4] [] [] t16272 = true := by
  decide +kernel
def t16271 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16271_ok : checkTreeNode 11 72 7 [5,0,0,1,6,2,0,3,0,4] [] [] t16271 = true := by
  decide +kernel
def t16270 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16270_ok : checkTreeNode 11 72 7 [5,0,6,1,0,2,0,3,0,4] [] [] t16270 = true := by
  decide +kernel
def t16269 : CertTree := (.branch false t35776 [(2,t35777),(4,t35778),(6,t35779),(8,t35780)])
theorem t16269_ok : checkTreeNode 11 72 7 [5,6,0,1,0,2,0,3,0,4] [] [] t16269 = true := by
  dsimp only [t16269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35776_ok,t35777_ok,t35778_ok,t35779_ok,t35780_ok]
  decide +kernel
def t16268 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16268_ok : checkTreeNode 11 72 7 [5,0,0,1,0,2,0,3,0,4] [6] [] t16268 = true := by
  decide +kernel
def t16267 : CertTree := (.branch false t35771 [(1,t35772),(2,t35773),(4,t35774),(6,t35775)])
theorem t16267_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,3,6,5] [] [] t16267 = true := by
  dsimp only [t16267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35771_ok,t35772_ok,t35773_ok,t35774_ok,t35775_ok]
  decide +kernel
def t16266 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16266_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,6,3,0,5] [] [] t16266 = true := by
  decide +kernel
def t16265 : CertTree := (.dual 10000 [(312,p 0xa94941528e612728939079a3082),(313,p 0xa94941524e610728839069a3082),(938,p 0xa92940739c48a1082),(156,p 0x14948739c48a1082),(781,p 0x52521ce70a1082)] [])
theorem t16265_ok : checkTreeNode 11 72 7 [4,0,0,1,6,2,0,3,0,5] [] [] t16265 = true := by
  decide +kernel
def t16264 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t16264_ok : checkTreeNode 11 72 7 [4,0,6,1,0,2,0,3,0,5] [] [] t16264 = true := by
  decide +kernel
def t16263 : CertTree := (.branch false t35766 [(2,t35767),(4,t35768),(6,t35769),(8,t35770)])
theorem t16263_ok : checkTreeNode 11 72 7 [4,6,0,1,0,2,0,3,0,5] [] [] t16263 = true := by
  dsimp only [t16263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35766_ok,t35767_ok,t35768_ok,t35769_ok,t35770_ok]
  decide +kernel
def t16262 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t16262_ok : checkTreeNode 11 72 7 [4,0,0,1,0,2,0,3,0,5] [6] [] t16262 = true := by
  decide +kernel
def t5670 : CertTree := (.dual 20 [(2,p 0x54a39878e520d249),(1,p 0x68c5209245),(4,p 0x143)] [])
theorem t5670_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,5,3,4] [] [] t5670 = true := by
  decide +kernel
def t5669 : CertTree := (.conflictDup 5 7 8 10)
theorem t5669_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,5,0,3,4] [] [] t5669 = true := by
  decide +kernel
def t5668 : CertTree := (.conflictDup 4 6 8 10)
theorem t5668_ok : checkTreeNode 11 72 6 [0,0,0,1,5,2,0,0,3,4] [] [] t5668 = true := by
  decide +kernel
def t5667 : CertTree := (.dual 9999 [(833,p 0xaaa49cc3c629031462c9),(417,p 0xaa641cc3462903146249),(208,p 0xaa239cc3452902946249),(209,p 0x39ce1c3),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t5667_ok : checkTreeNode 11 72 6 [0,0,5,1,0,2,0,0,3,4] [] [] t5667 = true := by
  decide +kernel
def t5666 : CertTree := (.branch false t16310 [(0,t16311),(2,t16312),(4,t16313),(6,t16314),(7,t16315)])
theorem t5666_ok : checkTreeNode 11 72 6 [0,5,0,1,0,2,0,0,3,4] [] [] t5666 = true := by
  dsimp only [t5666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16310_ok,t16311_ok,t16312_ok,t16313_ok,t16314_ok,t16315_ok]
  decide +kernel
def t5665 : CertTree := (.branch false t16304 [(1,t16305),(2,t16306),(4,t16307),(6,t16308),(7,t16309)])
theorem t5665_ok : checkTreeNode 11 72 6 [5,0,0,1,0,2,0,0,3,4] [] [] t5665 = true := by
  dsimp only [t5665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16304_ok,t16305_ok,t16306_ok,t16307_ok,t16308_ok,t16309_ok]
  decide +kernel
def t5664 : CertTree := (.dual 30 [(1,p 0x1554a39888e520d2cb),(2,p 0x1554839878c520b249),(2,p 0x153c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t5664_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,0,3,4] [5] [] t5664 = true := by
  decide +kernel
def t5663 : CertTree := (.branch false t16298 [(0,t16299),(2,t16300),(4,t16301),(6,t16302),(7,t16303)])
theorem t5663_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,0,0,3,5] [] [] t5663 = true := by
  dsimp only [t5663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16298_ok,t16299_ok,t16300_ok,t16301_ok,t16302_ok,t16303_ok]
  decide +kernel
def t5662 : CertTree := (.dual 10002 [(541,p 0x2a529229482a51cc44729068c310b),(270,p 0x2a529229482a51cc3c729068a3109),(270,p 0x2a529229482641cc3462904883109),(2568,p 0xa94a485)] [])
theorem t5662_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,0,5,3,0] [] [] t5662 = true := by
  decide +kernel
def t5661 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c4a0c3c729058a3109),(666,p 0x2a529254a41c420c3c72905883109),(4667,p 0x14a503)] [])
theorem t5661_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,5,0,3,0] [] [] t5661 = true := by
  decide +kernel
def t5660 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t5660_ok : checkTreeNode 11 72 6 [0,4,0,1,5,2,0,0,3,0] [] [] t5660 = true := by
  decide +kernel
def t5659 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5659_ok : checkTreeNode 11 72 6 [0,4,5,1,0,2,0,0,3,0] [] [] t5659 = true := by
  decide +kernel
def t5658 : CertTree := (.branch false t16292 [(2,t16293),(4,t16294),(6,t16295),(7,t16296),(9,t16297)])
theorem t5658_ok : checkTreeNode 11 72 6 [5,4,0,1,0,2,0,0,3,0] [] [] t5658 = true := by
  dsimp only [t5658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16292_ok,t16293_ok,t16294_ok,t16295_ok,t16296_ok,t16297_ok]
  decide +kernel
def t5657 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t5657_ok : checkTreeNode 11 72 6 [0,4,0,1,0,2,0,0,3,0] [5] [] t5657 = true := by
  decide +kernel
def t5656 : CertTree := (.branch false t16286 [(1,t16287),(2,t16288),(4,t16289),(6,t16290),(7,t16291)])
theorem t5656_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,0,3,5] [] [] t5656 = true := by
  dsimp only [t5656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16286_ok,t16287_ok,t16288_ok,t16289_ok,t16290_ok,t16291_ok]
  decide +kernel
def t5655 : CertTree := (.branch false t16280 [(1,t16281),(2,t16282),(4,t16283),(6,t16284),(9,t16285)])
theorem t5655_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,5,3,0] [] [] t5655 = true := by
  dsimp only [t5655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16280_ok,t16281_ok,t16282_ok,t16283_ok,t16284_ok,t16285_ok]
  decide +kernel
def t5654 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t5654_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,5,0,3,0] [] [] t5654 = true := by
  decide +kernel
def t5653 : CertTree := (.dual 16 [(1,p 0x2a529255528e612728839079a3082),(1,p 0x2a52924c739c48a1082),(1,p 0x2a52924c739c38a1082),(1,p 0x1529490a1082)] [])
theorem t5653_ok : checkTreeNode 11 72 6 [4,0,0,1,5,2,0,0,3,0] [] [] t5653 = true := by
  decide +kernel
def t5652 : CertTree := (.dual 10000 [(1207,p 0x2a529255324e61e314818a3122082),(172,p 0x2a529255320e61a314818a3122082),(173,p 0x1529492678e730d14a4122082),(172,p 0x2a529244f1ce60e1882)] [])
theorem t5652_ok : checkTreeNode 11 72 6 [4,0,5,1,0,2,0,0,3,0] [] [] t5652 = true := by
  decide +kernel
def t5651 : CertTree := (.branch false t16274 [(2,t16275),(4,t16276),(6,t16277),(7,t16278),(9,t16279)])
theorem t5651_ok : checkTreeNode 11 72 6 [4,5,0,1,0,2,0,0,3,0] [] [] t5651 = true := by
  dsimp only [t5651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16274_ok,t16275_ok,t16276_ok,t16277_ok,t16278_ok,t16279_ok]
  decide +kernel
def t5650 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc4472906962882),(2,p 0x54a524aaa41cc3c62905922082),(2,p 0x54a524a9e39cc34529038e1882),(1,p 0x54a52439ce14a50a1082),(9,p 0x5294)] [])
theorem t5650_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,0,3,0] [5] [] t5650 = true := by
  decide +kernel
def t5649 : CertTree := (.dual 4 [(1,p 0x44839868c5209245)] [])
theorem t5649_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,3,5,4] [] [] t5649 = true := by
  decide +kernel
def t5648 : CertTree := (.dual 10001 [(263,p 0x15292814938a49888e520d2cb),(1053,p 0xa94940a49c78c520b249),(789,p 0xa4a4294a145),(2895,p 0x3)] [])
theorem t5648_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,5,3,0,4] [] [] t5648 = true := by
  decide +kernel
def t5647 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e50e720d2cb),(2,p 0xa94941520e60e728b249),(2,p 0x54a4a078e73071c7),(1,p 0xa4a439ce145),(9,p 0x3)] [])
theorem t5647_ok : checkTreeNode 11 72 6 [0,0,0,1,5,2,0,3,0,4] [] [] t5647 = true := by
  decide +kernel
def t5646 : CertTree := (.dual 9999 [(833,p 0x1529282a49cc3c629031462c9),(417,p 0x1529282641cc3462903146249),(208,p 0x1529282239cc3452902946249),(209,p 0xa4a439ce1c3),(416,p 0x29290e7383),(3542,p 0x3)] [])
theorem t5646_ok : checkTreeNode 11 72 6 [0,0,5,1,0,2,0,3,0,4] [] [] t5646 = true := by
  decide +kernel
def t5645 : CertTree := (.dual 50 [(3,p 0x1529282a51cc44829068c3109),(1,p 0x1529282641cc3462906883109),(1,p 0x1529282641cc3462904883109),(1,p 0x1529282241cc3462904883109),(12,p 0x129483)] [])
theorem t5645_ok : checkTreeNode 11 72 6 [0,5,0,1,0,2,0,3,0,4] [] [] t5645 = true := by
  decide +kernel
def t5644 : CertTree := (.branch false t16268 [(1,t16269),(2,t16270),(4,t16271),(6,t16272),(8,t16273)])
theorem t5644_ok : checkTreeNode 11 72 6 [5,0,0,1,0,2,0,3,0,4] [] [] t5644 = true := by
  dsimp only [t5644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16268_ok,t16269_ok,t16270_ok,t16271_ok,t16272_ok,t16273_ok]
  decide +kernel
def t5643 : CertTree := (.dual 30 [(1,p 0x2a525054a39888e520d2cb),(2,p 0x2a525054839878c520b249),(2,p 0x2a52503c739868a52071c7),(1,p 0x14948739c294a145),(9,p 0x3)] [])
theorem t5643_ok : checkTreeNode 11 72 6 [0,0,0,1,0,2,0,3,0,4] [5] [] t5643 = true := by
  decide +kernel
def t5642 : CertTree := (.branch false t16262 [(1,t16263),(2,t16264),(4,t16265),(6,t16266),(8,t16267)])
theorem t5642_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,3,0,5] [] [] t5642 = true := by
  dsimp only [t5642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16262_ok,t16263_ok,t16264_ok,t16265_ok,t16266_ok,t16267_ok]
  decide +kernel
def t5641 : CertTree := (.dual 10005 [(385,p 0x2a529229482a51cc4c929069a3082),(769,p 0x2a529229482649cc3462905922082),(1538,p 0xa5281084)] [])
theorem t5641_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,3,5,0] [] [] t5641 = true := by
  decide +kernel
def t5640 : CertTree := (.dual 10001 [(263,p 0x2aa94940a49c524c4472906962882),(1053,p 0x1554a4a0524e3c62905922082),(789,p 0x2a525214a50a1082),(2895,p 0x5294)] [])
theorem t5640_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,5,3,0,0] [] [] t5640 = true := by
  decide +kernel
def t5639 : CertTree := (.dual 30 [(1,p 0x2aa94941528e61072873906962882),(2,p 0x1554a4a0a9073073945922082),(2,p 0xaaa52503c739838e1882),(1,p 0x2a52521ce70a1082),(9,p 0x5294)] [])
theorem t5639_ok : checkTreeNode 11 72 6 [4,0,0,1,5,2,0,3,0,0] [] [] t5639 = true := by
  decide +kernel
def t5638 : CertTree := (.dual 10002 [(833,p 0x2aa94941524e61a314818a3122082),(834,p 0x2aa94941320e61a314814a3122082)] [])
theorem t5638_ok : checkTreeNode 11 72 6 [4,0,5,1,0,2,0,3,0,0] [] [] t5638 = true := by
  decide +kernel
def t5637 : CertTree := (.dual 10000 [(227,p 0x2aa94941528e622414834618830c2),(455,p 0x2aa94941528e622394834518828c2),(454,p 0x2aa94941320e61a314824418820c2),(2273,p 0x2a4a52),(2955,p 0x5294)] [])
theorem t5637_ok : checkTreeNode 11 72 6 [4,5,0,1,0,2,0,3,0,0] [] [] t5637 = true := by
  decide +kernel
def t5636 : CertTree := (.dual 30 [(1,p 0x55529282a51cc4472906962882),(2,p 0x55529282a41cc3c62905922082),(2,p 0x55529281e39cc34529038e1882),(1,p 0x54a4a439ce14a50a1082),(9,p 0x5294)] [])
theorem t5636_ok : checkTreeNode 11 72 6 [4,0,0,1,0,2,0,3,0,0] [5] [] t5636 = true := by
  decide +kernel
def t1537 : CertTree := (.branch false t5664 [(0,t5665),(1,t5666),(2,t5667),(4,t5668),(6,t5669),(7,t5670)])
theorem t1537_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,0,3,4] [] [] t1537 = true := by
  dsimp only [t1537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5664_ok,t5665_ok,t5666_ok,t5667_ok,t5668_ok,t5669_ok,t5670_ok]
  decide +kernel
def t1536 : CertTree := (.dual 9999 [(714,p 0x54a524529054a39888e520d2cb),(119,p 0x54a524529054a39868c520d249),(238,p 0x54a52452904c839868c520d249),(2143,p 0x2a5292143),(834,p 0x14a503)] [])
theorem t1536_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,4,3,0] [] [] t1536 = true := by
  decide +kernel
def t1535 : CertTree := (.dual 9999 [(667,p 0x54a524a94838941878e520b2c9),(666,p 0x54a524a94838841878e520b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t1535_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,4,0,3,0] [] [] t1535 = true := by
  decide +kernel
def t1534 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e50e720d2cb),(2,p 0x2a529255520e60e728b249),(2,p 0x1529492a78e73071c7),(1,p 0x54a52439ce145),(9,p 0x14a503)] [])
theorem t1534_ok : checkTreeNode 11 72 5 [0,0,0,1,4,2,0,0,3,0] [] [] t1534 = true := by
  decide +kernel
def t1533 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729031462cb),(2,p 0x54a524aaa41cc3c62902946249),(2,p 0x2a529254f1ce61a29481c7),(1,p 0xa94a48739c294a145),(9,p 0x14a503)] [])
theorem t1533_ok : checkTreeNode 11 72 5 [0,0,4,1,0,2,0,0,3,0] [] [] t1533 = true := by
  decide +kernel
def t1532 : CertTree := (.branch false t5657 [(0,t5658),(2,t5659),(4,t5660),(6,t5661),(7,t5662),(9,t5663)])
theorem t1532_ok : checkTreeNode 11 72 5 [0,4,0,1,0,2,0,0,3,0] [] [] t1532 = true := by
  dsimp only [t1532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5657_ok,t5658_ok,t5659_ok,t5660_ok,t5661_ok,t5662_ok,t5663_ok]
  decide +kernel
def t1531 : CertTree := (.branch false t5650 [(1,t5651),(2,t5652),(4,t5653),(6,t5654),(7,t5655),(9,t5656)])
theorem t1531_ok : checkTreeNode 11 72 5 [4,0,0,1,0,2,0,0,3,0] [] [] t1531 = true := by
  dsimp only [t1531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5650_ok,t5651_ok,t5652_ok,t5653_ok,t5654_ok,t5655_ok,t5656_ok]
  decide +kernel
def t1530 : CertTree := (.dual 30 [(1,p 0xa94a49554a39888e520d2cb),(2,p 0xa94a49554839878c520b249),(2,p 0xa94a4953c739868a52071c7),(1,p 0xa94a48739c294a145),(9,p 0x14a503)] [])
theorem t1530_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,0,3,0] [4] [] t1530 = true := by
  decide +kernel
def t1529 : CertTree := (.branch false t5643 [(0,t5644),(1,t5645),(2,t5646),(4,t5647),(6,t5648),(8,t5649)])
theorem t1529_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,3,0,4] [] [] t1529 = true := by
  dsimp only [t1529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5643_ok,t5644_ok,t5645_ok,t5646_ok,t5647_ok,t5648_ok,t5649_ok]
  decide +kernel
def t1528 : CertTree := (.dual 10000 [(645,p 0x54a524529054a39888e520d2cb),(161,p 0x54a524529054839878c520d249),(162,p 0x54a524529054839878c520b249),(161,p 0x54a524529044839868c520b249),(1936,p 0x5294143),(2903,p 0x14a503)] [])
theorem t1528_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,3,4,0] [] [] t1528 = true := by
  decide +kernel
def t1527 : CertTree := (.dual 30 [(1,p 0x555292814938a49888e520d2cb),(2,p 0x2aa94940a49c78c520b249),(2,p 0x1554a4a068a52071c7),(1,p 0x54a4a4294a145),(9,p 0x14a503)] [])
theorem t1527_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,4,3,0,0] [] [] t1527 = true := by
  decide +kernel
def t1526 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e50e720d2cb),(2,p 0x2aa94941520e60e728b249),(2,p 0x1554a4a078e73071c7),(1,p 0x54a4a439ce145),(9,p 0x14a503)] [])
theorem t1526_ok : checkTreeNode 11 72 5 [0,0,0,1,4,2,0,3,0,0] [] [] t1526 = true := by
  decide +kernel
def t1525 : CertTree := (.dual 30 [(1,p 0x55529282a51cc44729031462cb),(2,p 0x55529282a41cc3c62902946249),(2,p 0x2aa94940f1ce61a29481c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t1525_ok : checkTreeNode 11 72 5 [0,0,4,1,0,2,0,3,0,0] [] [] t1525 = true := by
  decide +kernel
def t1524 : CertTree := (.dual 10006 [(455,p 0x55529282a51cc44829068c310d),(909,p 0x55529282641cc3462904883107),(1818,p 0xa929485),(909,p 0x14a503)] [])
theorem t1524_ok : checkTreeNode 11 72 5 [0,4,0,1,0,2,0,3,0,0] [] [] t1524 = true := by
  decide +kernel
def t1523 : CertTree := (.branch false t5636 [(1,t5637),(2,t5638),(4,t5639),(6,t5640),(8,t5641),(9,t5642)])
theorem t1523_ok : checkTreeNode 11 72 5 [4,0,0,1,0,2,0,3,0,0] [] [] t1523 = true := by
  dsimp only [t1523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5636_ok,t5637_ok,t5638_ok,t5639_ok,t5640_ok,t5641_ok,t5642_ok]
  decide +kernel
def t1522 : CertTree := (.dual 30 [(1,p 0xaaa525054a39888e520d2cb),(2,p 0xaaa525054839878c520b249),(2,p 0xaaa52503c739868a52071c7),(1,p 0xa94948739c294a145),(9,p 0x14a503)] [])
theorem t1522_ok : checkTreeNode 11 72 5 [0,0,0,1,0,2,0,3,0,0] [4] [] t1522 = true := by
  decide +kernel
def t284 : CertTree := (.dual 30 [(1,p 0x1555529072a88e520d2cb),(2,p 0x1555529072278c520b249),(2,p 0x55529081e68a52071c7),(1,p 0x1529291a294a145),(9,p 0x14a503)] [])
theorem t284_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,2,0,0,0] [3] [] t284 = true := by
  decide +kernel
def t282 : CertTree := (.branch false t1530 [(0,t1531),(1,t1532),(2,t1533),(4,t1534),(6,t1535),(7,t1536),(9,t1537)])
theorem t282_ok : checkTreeNode 11 72 4 [0,0,0,1,0,2,0,0,3,0] [] [] t282 = true := by
  dsimp only [t282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1530_ok,t1531_ok,t1532_ok,t1533_ok,t1534_ok,t1535_ok,t1536_ok,t1537_ok]
  decide +kernel
def t281 : CertTree := (.branch false t1522 [(0,t1523),(1,t1524),(2,t1525),(4,t1526),(6,t1527),(8,t1528),(9,t1529)])
theorem t281_ok : checkTreeNode 11 72 4 [0,0,0,1,0,2,0,3,0,0] [] [] t281 = true := by
  dsimp only [t281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1522_ok,t1523_ok,t1524_ok,t1525_ok,t1526_ok,t1527_ok,t1528_ok,t1529_ok]
  decide +kernel
end Pure11L72
