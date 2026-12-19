import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218763 : CertTree := (.conflictDup 3 6 7 9)
theorem t218763_ok : checkTreeNode 11 72 14 [3,7,0,1,11,6,2,13,5,4] [] [] t218763 = true := by
  decide +kernel
def t218762 : CertTree := (.conflictDup 1 3 3 7)
theorem t218762_ok : checkTreeNode 11 72 14 [3,7,13,1,11,6,2,0,5,4] [] [] t218762 = true := by
  decide +kernel
def t218761 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218761_ok : checkTreeNode 11 72 14 [3,7,0,1,11,6,2,0,5,4] [13] [] t218761 = true := by
  decide +kernel
def t218760 : CertTree := (.conflictDup 0 4 7 10)
theorem t218760_ok : checkTreeNode 11 72 14 [3,7,11,1,0,6,2,13,5,4] [] [] t218760 = true := by
  decide +kernel
def t218759 : CertTree := (.conflictDup 0 3 4 7)
theorem t218759_ok : checkTreeNode 11 72 14 [3,7,11,1,13,6,2,0,5,4] [] [] t218759 = true := by
  decide +kernel
def t218758 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218758_ok : checkTreeNode 11 72 14 [3,7,11,1,0,6,2,0,5,4] [13] [] t218758 = true := by
  decide +kernel
def t218757 : CertTree := (.conflictDup 4 6 7 10)
theorem t218757_ok : checkTreeNode 11 72 14 [3,8,0,1,6,13,2,10,5,4] [] [] t218757 = true := by
  decide +kernel
def t218756 : CertTree := (.conflictDup 1 3 6 10)
theorem t218756_ok : checkTreeNode 11 72 14 [3,8,13,1,6,0,2,10,5,4] [] [] t218756 = true := by
  decide +kernel
def t218755 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218755_ok : checkTreeNode 11 72 14 [3,8,0,1,6,0,2,10,5,4] [13] [] t218755 = true := by
  decide +kernel
def t218754 : CertTree := (.conflictDup 0 4 5 8)
theorem t218754_ok : checkTreeNode 11 72 14 [3,6,10,1,0,5,2,13,8,4] [] [] t218754 = true := by
  decide +kernel
def t218753 : CertTree := (.conflictDup 0 4 4 7)
theorem t218753_ok : checkTreeNode 11 72 14 [3,6,10,1,13,5,2,0,8,4] [] [] t218753 = true := by
  decide +kernel
def t218752 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218752_ok : checkTreeNode 11 72 14 [3,6,10,1,0,5,2,0,8,4] [13] [] t218752 = true := by
  decide +kernel
def t218751 : CertTree := (.conflictDup 3 6 7 9)
theorem t218751_ok : checkTreeNode 11 72 14 [3,5,0,1,11,7,2,13,6,4] [] [] t218751 = true := by
  decide +kernel
def t218750 : CertTree := (.conflictDup 1 3 4 6)
theorem t218750_ok : checkTreeNode 11 72 14 [3,5,13,1,11,7,2,0,6,4] [] [] t218750 = true := by
  decide +kernel
def t218749 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218749_ok : checkTreeNode 11 72 14 [3,5,0,1,11,7,2,0,6,4] [13] [] t218749 = true := by
  decide +kernel
def t218748 : CertTree := (.conflictDup 0 3 7 9)
theorem t218748_ok : checkTreeNode 11 72 14 [3,5,11,1,0,7,2,13,6,4] [] [] t218748 = true := by
  decide +kernel
def t218747 : CertTree := (.conflictDup 0 4 4 6)
theorem t218747_ok : checkTreeNode 11 72 14 [3,5,11,1,13,7,2,0,6,4] [] [] t218747 = true := by
  decide +kernel
def t218746 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218746_ok : checkTreeNode 11 72 14 [3,5,11,1,0,7,2,0,6,4] [13] [] t218746 = true := by
  decide +kernel
def t218745 : CertTree := (.conflictDup 4 6 7 10)
theorem t218745_ok : checkTreeNode 11 72 14 [3,4,0,1,8,13,2,10,6,5] [] [] t218745 = true := by
  decide +kernel
def t218744 : CertTree := (.conflictDup 0 4 7 10)
theorem t218744_ok : checkTreeNode 11 72 14 [3,4,13,1,8,0,2,10,6,5] [] [] t218744 = true := by
  decide +kernel
def t218743 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218743_ok : checkTreeNode 11 72 14 [3,4,0,1,8,0,2,10,6,5] [13] [] t218743 = true := by
  decide +kernel
def t218742 : CertTree := (.conflictDup 3 6 7 9)
theorem t218742_ok : checkTreeNode 11 72 14 [3,4,0,1,8,10,2,13,6,5] [] [] t218742 = true := by
  decide +kernel
def t218741 : CertTree := (.conflictDup 0 3 4 7)
theorem t218741_ok : checkTreeNode 11 72 14 [3,4,13,1,8,10,2,0,6,5] [] [] t218741 = true := by
  decide +kernel
def t218740 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t218740_ok : checkTreeNode 11 72 14 [3,4,0,1,8,10,2,0,6,5] [13] [] t218740 = true := by
  decide +kernel
def t204759 : CertTree := (.branch false t218761 [(2,t218762),(7,t218763)])
theorem t204759_ok : checkTreeNode 11 72 13 [3,7,0,1,11,6,2,0,5,4] [] [] t204759 = true := by
  dsimp only [t204759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218761_ok,t218762_ok,t218763_ok]
  decide +kernel
def t204758 : CertTree := (.branch false t218758 [(4,t218759),(7,t218760)])
theorem t204758_ok : checkTreeNode 11 72 13 [3,7,11,1,0,6,2,0,5,4] [] [] t204758 = true := by
  dsimp only [t204758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218758_ok,t218759_ok,t218760_ok]
  decide +kernel
def t204757 : CertTree := (.branch false t218755 [(2,t218756),(5,t218757)])
theorem t204757_ok : checkTreeNode 11 72 13 [3,8,0,1,6,0,2,10,5,4] [] [] t204757 = true := by
  dsimp only [t204757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218755_ok,t218756_ok,t218757_ok]
  decide +kernel
def t204756 : CertTree := (.branch false t218752 [(4,t218753),(7,t218754)])
theorem t204756_ok : checkTreeNode 11 72 13 [3,6,10,1,0,5,2,0,8,4] [] [] t204756 = true := by
  dsimp only [t204756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218752_ok,t218753_ok,t218754_ok]
  decide +kernel
def t204755 : CertTree := (.branch false t218749 [(2,t218750),(7,t218751)])
theorem t204755_ok : checkTreeNode 11 72 13 [3,5,0,1,11,7,2,0,6,4] [] [] t204755 = true := by
  dsimp only [t204755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218749_ok,t218750_ok,t218751_ok]
  decide +kernel
def t204754 : CertTree := (.branch false t218746 [(4,t218747),(7,t218748)])
theorem t204754_ok : checkTreeNode 11 72 13 [3,5,11,1,0,7,2,0,6,4] [] [] t204754 = true := by
  dsimp only [t204754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218746_ok,t218747_ok,t218748_ok]
  decide +kernel
def t204753 : CertTree := (.branch false t218743 [(2,t218744),(5,t218745)])
theorem t204753_ok : checkTreeNode 11 72 13 [3,4,0,1,8,0,2,10,6,5] [] [] t204753 = true := by
  dsimp only [t204753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218743_ok,t218744_ok,t218745_ok]
  decide +kernel
def t204752 : CertTree := (.branch false t218740 [(2,t218741),(7,t218742)])
theorem t204752_ok : checkTreeNode 11 72 13 [3,4,0,1,8,10,2,0,6,5] [] [] t204752 = true := by
  dsimp only [t204752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218740_ok,t218741_ok,t218742_ok]
  decide +kernel
def t179558 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t179558_ok : checkTreeNode 11 72 12 [3,7,0,1,0,6,2,11,5,4] [] [] t179558 = true := by
  decide +kernel
def t179557 : CertTree := (.advance 3 5 t204759)
theorem t179557_ok : checkTreeNode 11 72 12 [3,7,0,1,11,6,2,0,5,4] [] [] t179557 = true := by
  dsimp only [t179557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204759_ok]
  decide +kernel
def t179556 : CertTree := (.advance 2 4 t204758)
theorem t179556_ok : checkTreeNode 11 72 12 [3,7,11,1,0,6,2,0,5,4] [] [] t179556 = true := by
  dsimp only [t179556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204758_ok]
  decide +kernel
def t179555 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t179555_ok : checkTreeNode 11 72 12 [3,7,0,1,0,6,2,0,5,4] [11] [] t179555 = true := by
  decide +kernel
def t179554 : CertTree := (.advance 6 8 t204757)
theorem t179554_ok : checkTreeNode 11 72 12 [3,8,0,1,6,0,2,10,5,4] [] [] t179554 = true := by
  dsimp only [t179554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204757_ok]
  decide +kernel
def t179553 : CertTree := (.advance 8 10 t204756)
theorem t179553_ok : checkTreeNode 11 72 12 [3,6,10,1,0,5,2,0,8,4] [] [] t179553 = true := by
  dsimp only [t179553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204756_ok]
  decide +kernel
def t179552 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t179552_ok : checkTreeNode 11 72 12 [3,5,0,1,0,7,2,11,6,4] [] [] t179552 = true := by
  decide +kernel
def t179551 : CertTree := (.advance 3 5 t204755)
theorem t179551_ok : checkTreeNode 11 72 12 [3,5,0,1,11,7,2,0,6,4] [] [] t179551 = true := by
  dsimp only [t179551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204755_ok]
  decide +kernel
def t179550 : CertTree := (.advance 2 4 t204754)
theorem t179550_ok : checkTreeNode 11 72 12 [3,5,11,1,0,7,2,0,6,4] [] [] t179550 = true := by
  dsimp only [t179550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204754_ok]
  decide +kernel
def t179549 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t179549_ok : checkTreeNode 11 72 12 [3,5,0,1,0,7,2,0,6,4] [11] [] t179549 = true := by
  decide +kernel
def t179548 : CertTree := (.advance 6 8 t204753)
theorem t179548_ok : checkTreeNode 11 72 12 [3,4,0,1,8,0,2,10,6,5] [] [] t179548 = true := by
  dsimp only [t179548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204753_ok]
  decide +kernel
def t179547 : CertTree := (.advance 5 7 t204752)
theorem t179547_ok : checkTreeNode 11 72 12 [3,4,0,1,8,10,2,0,6,5] [] [] t179547 = true := by
  dsimp only [t179547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204752_ok]
  decide +kernel
def t145759 : CertTree := (.branch false t179555 [(2,t179556),(4,t179557),(7,t179558)])
theorem t145759_ok : checkTreeNode 11 72 11 [3,7,0,1,0,6,2,0,5,4] [] [] t145759 = true := by
  dsimp only [t145759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179555_ok,t179556_ok,t179557_ok,t179558_ok]
  decide +kernel
def t145758 : CertTree := (.advance 0 2 t179554)
theorem t145758_ok : checkTreeNode 11 72 11 [3,8,0,1,6,0,2,10,5,4] [] [] t145758 = true := by
  dsimp only [t145758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179554_ok]
  decide +kernel
def t145757 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t145757_ok : checkTreeNode 11 72 11 [3,8,0,1,6,10,2,0,5,4] [] [] t145757 = true := by
  decide +kernel
def t145756 : CertTree := (.conflictDup 0 2 2 4)
theorem t145756_ok : checkTreeNode 11 72 11 [3,8,10,1,6,0,2,0,5,4] [] [] t145756 = true := by
  decide +kernel
def t145755 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145755_ok : checkTreeNode 11 72 11 [3,8,0,1,6,0,2,0,5,4] [10] [] t145755 = true := by
  decide +kernel
def t145754 : CertTree := (.conflictDup 6 8 8 10)
theorem t145754_ok : checkTreeNode 11 72 11 [3,6,0,1,0,5,2,10,8,4] [] [] t145754 = true := by
  decide +kernel
def t145753 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t145753_ok : checkTreeNode 11 72 11 [3,6,0,1,10,5,2,0,8,4] [] [] t145753 = true := by
  decide +kernel
def t145752 : CertTree := (.advance 2 4 t179553)
theorem t145752_ok : checkTreeNode 11 72 11 [3,6,10,1,0,5,2,0,8,4] [] [] t145752 = true := by
  dsimp only [t145752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179553_ok]
  decide +kernel
def t145751 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(714,p 0x14a50e18c4),(2143,p 0x294a)] [])
theorem t145751_ok : checkTreeNode 11 72 11 [3,6,0,1,0,5,2,0,8,4] [10] [] t145751 = true := by
  decide +kernel
def t145750 : CertTree := (.branch false t179549 [(2,t179550),(4,t179551),(7,t179552)])
theorem t145750_ok : checkTreeNode 11 72 11 [3,5,0,1,0,7,2,0,6,4] [] [] t145750 = true := by
  dsimp only [t145750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179549_ok,t179550_ok,t179551_ok,t179552_ok]
  decide +kernel
def t145749 : CertTree := (.advance 8 10 t179548)
theorem t145749_ok : checkTreeNode 11 72 11 [3,4,0,1,8,0,2,10,6,5] [] [] t145749 = true := by
  dsimp only [t145749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179548_ok]
  decide +kernel
def t145748 : CertTree := (.advance 8 10 t179547)
theorem t145748_ok : checkTreeNode 11 72 11 [3,4,0,1,8,10,2,0,6,5] [] [] t145748 = true := by
  dsimp only [t145748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179547_ok]
  decide +kernel
def t145747 : CertTree := (.conflictDup 2 4 8 10)
theorem t145747_ok : checkTreeNode 11 72 11 [3,4,10,1,8,0,2,0,6,5] [] [] t145747 = true := by
  decide +kernel
def t145746 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t145746_ok : checkTreeNode 11 72 11 [3,4,0,1,8,0,2,0,6,5] [10] [] t145746 = true := by
  decide +kernel
def t106685 : CertTree := (.advance 0 2 t145759)
theorem t106685_ok : checkTreeNode 11 72 10 [3,7,0,1,0,6,2,0,5,4] [] [] t106685 = true := by
  dsimp only [t106685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145759_ok]
  decide +kernel
def t106684 : CertTree := (.branch false t145755 [(2,t145756),(5,t145757),(7,t145758)])
theorem t106684_ok : checkTreeNode 11 72 10 [3,8,0,1,6,0,2,0,5,4] [] [] t106684 = true := by
  dsimp only [t106684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145755_ok,t145756_ok,t145757_ok,t145758_ok]
  decide +kernel
def t106683 : CertTree := (.branch false t145751 [(2,t145752),(4,t145753),(7,t145754)])
theorem t106683_ok : checkTreeNode 11 72 10 [3,6,0,1,0,5,2,0,8,4] [] [] t106683 = true := by
  dsimp only [t106683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145751_ok,t145752_ok,t145753_ok,t145754_ok]
  decide +kernel
def t106682 : CertTree := (.advance 8 10 t145750)
theorem t106682_ok : checkTreeNode 11 72 10 [3,5,0,1,0,7,2,0,6,4] [] [] t106682 = true := by
  dsimp only [t106682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145750_ok]
  decide +kernel
def t106681 : CertTree := (.conflictDup 5 7 8 10)
theorem t106681_ok : checkTreeNode 11 72 10 [3,4,0,1,0,9,2,8,6,5] [] [] t106681 = true := by
  decide +kernel
def t106680 : CertTree := (.conflictDup 3 5 6 8)
theorem t106680_ok : checkTreeNode 11 72 10 [3,4,0,1,9,0,2,8,6,5] [] [] t106680 = true := by
  decide +kernel
def t106679 : CertTree := (.conflictDup 1 4 7 9)
theorem t106679_ok : checkTreeNode 11 72 10 [3,4,9,1,0,0,2,8,6,5] [] [] t106679 = true := by
  decide +kernel
def t106678 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106678_ok : checkTreeNode 11 72 10 [3,4,0,1,0,0,2,8,6,5] [9] [] t106678 = true := by
  decide +kernel
def t106677 : CertTree := (.conflictDup 6 8 8 10)
theorem t106677_ok : checkTreeNode 11 72 10 [3,4,0,1,0,8,2,9,6,5] [] [] t106677 = true := by
  decide +kernel
def t106676 : CertTree := (.conflictDup 3 5 5 7)
theorem t106676_ok : checkTreeNode 11 72 10 [3,4,0,1,9,8,2,0,6,5] [] [] t106676 = true := by
  decide +kernel
def t106675 : CertTree := (.conflictDup 2 4 5 7)
theorem t106675_ok : checkTreeNode 11 72 10 [3,4,9,1,0,8,2,0,6,5] [] [] t106675 = true := by
  decide +kernel
def t106674 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t106674_ok : checkTreeNode 11 72 10 [3,4,0,1,0,8,2,0,6,5] [9] [] t106674 = true := by
  decide +kernel
def t106673 : CertTree := (.branch false t145746 [(2,t145747),(5,t145748),(7,t145749)])
theorem t106673_ok : checkTreeNode 11 72 10 [3,4,0,1,8,0,2,0,6,5] [] [] t106673 = true := by
  dsimp only [t106673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145746_ok,t145747_ok,t145748_ok,t145749_ok]
  decide +kernel
def t67369 : CertTree := (.advance 8 10 t106685)
theorem t67369_ok : checkTreeNode 11 72 9 [3,7,0,1,0,6,2,0,5,4] [] [] t67369 = true := by
  dsimp only [t67369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106685_ok]
  decide +kernel
def t67368 : CertTree := (.dual 9999 [(667,p 0x98e62873105962082),(666,p 0x88e62873105922082),(1334,p 0x1084)] [])
theorem t67368_ok : checkTreeNode 11 72 9 [3,0,0,1,6,0,2,8,5,4] [] [] t67368 = true := by
  decide +kernel
def t67367 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t67367_ok : checkTreeNode 11 72 9 [3,0,0,1,6,8,2,0,5,4] [] [] t67367 = true := by
  decide +kernel
def t67366 : CertTree := (.conflictDup 2 4 8 10)
theorem t67366_ok : checkTreeNode 11 72 9 [3,0,8,1,6,0,2,0,5,4] [] [] t67366 = true := by
  decide +kernel
def t67365 : CertTree := (.advance 8 10 t106684)
theorem t67365_ok : checkTreeNode 11 72 9 [3,8,0,1,6,0,2,0,5,4] [] [] t67365 = true := by
  dsimp only [t67365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106684_ok]
  decide +kernel
def t67364 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t67364_ok : checkTreeNode 11 72 9 [3,0,0,1,6,0,2,0,5,4] [8] [] t67364 = true := by
  decide +kernel
def t67363 : CertTree := (.dual 10000 [(263,p 0xaa241481ca3162882),(1316,p 0x89a314814a3122082)] [])
theorem t67363_ok : checkTreeNode 11 72 9 [3,0,6,1,0,0,2,8,5,4] [] [] t67363 = true := by
  decide +kernel
def t67362 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394818a3122082),(2,p 0x1084)] [])
theorem t67362_ok : checkTreeNode 11 72 9 [3,0,6,1,0,8,2,0,5,4] [] [] t67362 = true := by
  decide +kernel
def t67361 : CertTree := (.conflictDup 3 5 8 10)
theorem t67361_ok : checkTreeNode 11 72 9 [3,0,6,1,8,0,2,0,5,4] [] [] t67361 = true := by
  decide +kernel
def t67360 : CertTree := (.dual 9999 [(588,p 0x2a520e4cf1ca40e51852882942),(1765,p 0x4c841c7962948),(294,p 0x398c)] [])
theorem t67360_ok : checkTreeNode 11 72 9 [3,8,6,1,0,0,2,0,5,4] [] [] t67360 = true := by
  decide +kernel
def t67359 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t67359_ok : checkTreeNode 11 72 9 [3,0,6,1,0,0,2,0,5,4] [8] [] t67359 = true := by
  decide +kernel
def t67358 : CertTree := (.advance 0 2 t106683)
theorem t67358_ok : checkTreeNode 11 72 9 [3,6,0,1,0,5,2,0,8,4] [] [] t67358 = true := by
  dsimp only [t67358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106683_ok]
  decide +kernel
def t67357 : CertTree := (.dual 20 [(1,p 0x54a4a0524e29262241482c518820c2),(1,p 0x54a4a0524e25261e394824418820c2),(1,p 0x2a525025271a314824418820c2)] [])
theorem t67357_ok : checkTreeNode 11 72 9 [3,6,0,1,0,5,2,8,0,4] [] [] t67357 = true := by
  decide +kernel
def t67356 : CertTree := (.conflictDup 0 2 3 5)
theorem t67356_ok : checkTreeNode 11 72 9 [3,6,0,1,8,5,2,0,0,4] [] [] t67356 = true := by
  decide +kernel
def t67355 : CertTree := (.conflictDup 0 2 2 4)
theorem t67355_ok : checkTreeNode 11 72 9 [3,6,8,1,0,5,2,0,0,4] [] [] t67355 = true := by
  decide +kernel
def t67354 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t67354_ok : checkTreeNode 11 72 9 [3,6,0,1,0,5,2,0,0,4] [8] [] t67354 = true := by
  decide +kernel
def t67353 : CertTree := (.advance 5 7 t106682)
theorem t67353_ok : checkTreeNode 11 72 9 [3,5,0,1,0,7,2,0,6,4] [] [] t67353 = true := by
  dsimp only [t67353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106682_ok]
  decide +kernel
def t67352 : CertTree := (.branch false t106678 [(2,t106679),(4,t106680),(5,t106681)])
theorem t67352_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,2,8,6,5] [] [] t67352 = true := by
  dsimp only [t67352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106678_ok,t106679_ok,t106680_ok,t106681_ok]
  decide +kernel
def t67351 : CertTree := (.branch false t106674 [(2,t106675),(4,t106676),(7,t106677)])
theorem t67351_ok : checkTreeNode 11 72 9 [3,4,0,1,0,8,2,0,6,5] [] [] t67351 = true := by
  dsimp only [t67351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106674_ok,t106675_ok,t106676_ok,t106677_ok]
  decide +kernel
def t67350 : CertTree := (.advance 3 5 t106673)
theorem t67350_ok : checkTreeNode 11 72 9 [3,4,0,1,8,0,2,0,6,5] [] [] t67350 = true := by
  dsimp only [t67350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106673_ok]
  decide +kernel
def t67349 : CertTree := (.dual 10002 [(1429,p 0xa92838f2c52902946),(2857,p 0x84207962948),(1428,p 0x318c)] [])
theorem t67349_ok : checkTreeNode 11 72 9 [3,4,8,1,0,0,2,0,6,5] [] [] t67349 = true := by
  decide +kernel
def t67348 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t67348_ok : checkTreeNode 11 72 9 [3,4,0,1,0,0,2,0,6,5] [8] [] t67348 = true := by
  decide +kernel
def t35903 : CertTree := (.conflictDup 6 8 8 10)
theorem t35903_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,2,7,5,4] [] [] t35903 = true := by
  decide +kernel
def t35902 : CertTree := (.conflictDup 3 5 5 7)
theorem t35902_ok : checkTreeNode 11 72 8 [3,0,0,1,7,6,2,0,5,4] [] [] t35902 = true := by
  decide +kernel
def t35901 : CertTree := (.conflictDup 2 4 5 7)
theorem t35901_ok : checkTreeNode 11 72 8 [3,0,7,1,0,6,2,0,5,4] [] [] t35901 = true := by
  decide +kernel
def t35900 : CertTree := (.advance 5 7 t67369)
theorem t35900_ok : checkTreeNode 11 72 8 [3,7,0,1,0,6,2,0,5,4] [] [] t35900 = true := by
  dsimp only [t35900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67369_ok]
  decide +kernel
def t35899 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t35899_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,2,0,5,4] [7] [] t35899 = true := by
  decide +kernel
def t35898 : CertTree := (.branch false t67364 [(1,t67365),(2,t67366),(5,t67367),(7,t67368)])
theorem t35898_ok : checkTreeNode 11 72 8 [3,0,0,1,6,0,2,0,5,4] [] [] t35898 = true := by
  dsimp only [t35898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67364_ok,t67365_ok,t67366_ok,t67367_ok,t67368_ok]
  decide +kernel
def t35897 : CertTree := (.branch false t67359 [(1,t67360),(4,t67361),(5,t67362),(7,t67363)])
theorem t35897_ok : checkTreeNode 11 72 8 [3,0,6,1,0,0,2,0,5,4] [] [] t35897 = true := by
  dsimp only [t35897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67359_ok,t67360_ok,t67361_ok,t67362_ok,t67363_ok]
  decide +kernel
def t35896 : CertTree := (.branch false t67354 [(2,t67355),(4,t67356),(7,t67357),(8,t67358)])
theorem t35896_ok : checkTreeNode 11 72 8 [3,6,0,1,0,5,2,0,0,4] [] [] t35896 = true := by
  dsimp only [t35896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67354_ok,t67355_ok,t67356_ok,t67357_ok,t67358_ok]
  decide +kernel
def t35895 : CertTree := (.dual 2 [(1,p 0xf2c529020c6)] [])
theorem t35895_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,2,7,6,4] [] [] t35895 = true := by
  decide +kernel
def t35894 : CertTree := (.advance 0 2 t67353)
theorem t35894_ok : checkTreeNode 11 72 8 [3,5,0,1,0,7,2,0,6,4] [] [] t35894 = true := by
  dsimp only [t35894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67353_ok]
  decide +kernel
def t35893 : CertTree := (.conflictDup 0 2 3 5)
theorem t35893_ok : checkTreeNode 11 72 8 [3,5,0,1,7,0,2,0,6,4] [] [] t35893 = true := by
  decide +kernel
def t35892 : CertTree := (.conflictDup 0 2 2 4)
theorem t35892_ok : checkTreeNode 11 72 8 [3,5,7,1,0,0,2,0,6,4] [] [] t35892 = true := by
  decide +kernel
def t35891 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t35891_ok : checkTreeNode 11 72 8 [3,5,0,1,0,0,2,0,6,4] [7] [] t35891 = true := by
  decide +kernel
def t35890 : CertTree := (.branch false t67348 [(2,t67349),(4,t67350),(5,t67351),(7,t67352)])
theorem t35890_ok : checkTreeNode 11 72 8 [3,4,0,1,0,0,2,0,6,5] [] [] t35890 = true := by
  dsimp only [t35890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67348_ok,t67349_ok,t67350_ok,t67351_ok,t67352_ok]
  decide +kernel
def t16423 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16423_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,2,6,5,4] [] [] t16423 = true := by
  decide +kernel
def t16422 : CertTree := (.branch false t35899 [(1,t35900),(2,t35901),(4,t35902),(7,t35903)])
theorem t16422_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,2,0,5,4] [] [] t16422 = true := by
  dsimp only [t16422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35899_ok,t35900_ok,t35901_ok,t35902_ok,t35903_ok]
  decide +kernel
def t16421 : CertTree := (.advance 3 5 t35898)
theorem t16421_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,2,0,5,4] [] [] t16421 = true := by
  dsimp only [t16421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35898_ok]
  decide +kernel
def t16420 : CertTree := (.advance 2 4 t35897)
theorem t16420_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,2,0,5,4] [] [] t16420 = true := by
  dsimp only [t16420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35897_ok]
  decide +kernel
def t16419 : CertTree := (.conflictDup 0 2 8 10)
theorem t16419_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,2,0,5,4] [] [] t16419 = true := by
  decide +kernel
def t16418 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16418_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,2,0,5,4] [6] [] t16418 = true := by
  decide +kernel
def t16417 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16417_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,2,0,6,4] [] [] t16417 = true := by
  decide +kernel
def t16416 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c3c72905922082)] [])
theorem t16416_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,2,6,0,4] [] [] t16416 = true := by
  decide +kernel
def t16415 : CertTree := (.conflictDup 3 5 5 7)
theorem t16415_ok : checkTreeNode 11 72 7 [3,0,0,1,6,5,2,0,0,4] [] [] t16415 = true := by
  decide +kernel
def t16414 : CertTree := (.conflictDup 2 4 5 7)
theorem t16414_ok : checkTreeNode 11 72 7 [3,0,6,1,0,5,2,0,0,4] [] [] t16414 = true := by
  decide +kernel
def t16413 : CertTree := (.advance 5 7 t35896)
theorem t16413_ok : checkTreeNode 11 72 7 [3,6,0,1,0,5,2,0,0,4] [] [] t16413 = true := by
  dsimp only [t16413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35896_ok]
  decide +kernel
def t16412 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t16412_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,2,0,0,4] [6] [] t16412 = true := by
  decide +kernel
def t16411 : CertTree := (.branch false t35891 [(2,t35892),(4,t35893),(5,t35894),(7,t35895)])
theorem t16411_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,2,0,6,4] [] [] t16411 = true := by
  dsimp only [t16411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35891_ok,t35892_ok,t35893_ok,t35894_ok,t35895_ok]
  decide +kernel
def t16410 : CertTree := (.conflictDup 0 2 6 8)
theorem t16410_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,2,6,0,4] [] [] t16410 = true := by
  decide +kernel
def t16409 : CertTree := (.conflictDup 0 2 5 7)
theorem t16409_ok : checkTreeNode 11 72 7 [3,5,0,1,0,6,2,0,0,4] [] [] t16409 = true := by
  decide +kernel
def t16408 : CertTree := (.dual 10000 [(741,p 0xaaa520e4c831441882c518828c2),(370,p 0xaaa520e44731439882c518828c2),(2593,p 0x4a52)] [])
theorem t16408_ok : checkTreeNode 11 72 7 [3,5,0,1,6,0,2,0,0,4] [] [] t16408 = true := by
  decide +kernel
def t16407 : CertTree := (.dual 8 [(1,p 0x2aa90838f3452902946),(1,p 0x55121071e314a),(2,p 0x1321081a294a)] [])
theorem t16407_ok : checkTreeNode 11 72 7 [3,5,6,1,0,0,2,0,0,4] [] [] t16407 = true := by
  decide +kernel
def t16406 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t16406_ok : checkTreeNode 11 72 7 [3,5,0,1,0,0,2,0,0,4] [6] [] t16406 = true := by
  decide +kernel
def t16405 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16405_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,2,6,4,5] [] [] t16405 = true := by
  decide +kernel
def t16404 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72906922082),(2,p 0x1084)] [])
theorem t16404_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,2,0,4,5] [] [] t16404 = true := by
  decide +kernel
def t16403 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t16403_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,2,0,4,5] [] [] t16403 = true := by
  decide +kernel
def t16402 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a3162082),(666,p 0x54a41c89e394814a3122082),(1334,p 0x1084)] [])
theorem t16402_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,2,0,4,5] [] [] t16402 = true := by
  decide +kernel
def t16401 : CertTree := (.conflictDup 0 2 8 10)
theorem t16401_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,2,0,4,5] [] [] t16401 = true := by
  decide +kernel
def t16400 : CertTree := (.dual 30 [(1,p 0xa9483954472906962882),(2,p 0xa9483913c62905922082),(2,p 0x14840f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16400_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,2,0,4,5] [6] [] t16400 = true := by
  decide +kernel
def t16399 : CertTree := (.advance 0 2 t35890)
theorem t16399_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,2,0,6,5] [] [] t16399 = true := by
  dsimp only [t16399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35890_ok]
  decide +kernel
def t16398 : CertTree := (.dual 9999 [(667,p 0xa94940a49c99e39482c518820c2),(666,p 0xa94940a49c89e39482c418820c2),(1334,p 0x4a52)] [])
theorem t16398_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,2,6,0,5] [] [] t16398 = true := by
  decide +kernel
def t16397 : CertTree := (.dual 20 [(1,p 0xaaa520e25061e39482c418820c2),(1,p 0xaaa4a0e21061e39482c418820c2),(1,p 0xaaa4a0e21061e394824418820c2),(3,p 0x4a52)] [])
theorem t16397_ok : checkTreeNode 11 72 7 [3,4,0,1,0,6,2,0,0,5] [] [] t16397 = true := by
  decide +kernel
def t16396 : CertTree := (.conflictDup 0 2 3 5)
theorem t16396_ok : checkTreeNode 11 72 7 [3,4,0,1,6,0,2,0,0,5] [] [] t16396 = true := by
  decide +kernel
def t16395 : CertTree := (.conflictDup 0 2 2 4)
theorem t16395_ok : checkTreeNode 11 72 7 [3,4,6,1,0,0,2,0,0,5] [] [] t16395 = true := by
  decide +kernel
def t16394 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t16394_ok : checkTreeNode 11 72 7 [3,4,0,1,0,0,2,0,0,5] [6] [] t16394 = true := by
  decide +kernel
def t5719 : CertTree := (.branch false t16418 [(1,t16419),(2,t16420),(4,t16421),(5,t16422),(7,t16423)])
theorem t5719_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,2,0,5,4] [] [] t5719 = true := by
  dsimp only [t5719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16418_ok,t16419_ok,t16420_ok,t16421_ok,t16422_ok,t16423_ok]
  decide +kernel
def t5718 : CertTree := (.dual 10002 [(1333,p 0x1529281493913c72905922082),(334,p 0x15292814938f2c529048a1082)] [])
theorem t5718_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,2,5,0,4] [] [] t5718 = true := by
  decide +kernel
def t5717 : CertTree := (.branch false t16412 [(1,t16413),(2,t16414),(4,t16415),(7,t16416),(8,t16417)])
theorem t5717_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,2,0,0,4] [] [] t5717 = true := by
  dsimp only [t5717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16412_ok,t16413_ok,t16414_ok,t16415_ok,t16416_ok,t16417_ok]
  decide +kernel
def t5716 : CertTree := (.dual 9997 [(588,p 0x1554a41c99062883105962882),(588,p 0x1554a41c88e62873105962082),(1177,p 0x94a41084)] [])
theorem t5716_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,2,0,0,4] [] [] t5716 = true := by
  decide +kernel
def t5715 : CertTree := (.dual 10001 [(339,p 0x1554a41c99e39481ca3162882),(1017,p 0x1554a41c89e314814a3122082),(85,p 0xaa2420e3cb14a4122082),(169,p 0x52521cc6121082)] [])
theorem t5715_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,2,0,0,4] [] [] t5715 = true := by
  decide +kernel
def t5714 : CertTree := (.branch false t16406 [(2,t16407),(4,t16408),(5,t16409),(7,t16410),(8,t16411)])
theorem t5714_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,2,0,0,4] [] [] t5714 = true := by
  dsimp only [t5714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16406_ok,t16407_ok,t16408_ok,t16409_ok,t16410_ok,t16411_ok]
  decide +kernel
def t5713 : CertTree := (.dual 30 [(1,p 0x2aa9483954472906962882),(2,p 0x2aa9483913c62905922082),(2,p 0xa94840f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t5713_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,2,0,0,4] [5] [] t5713 = true := by
  decide +kernel
def t5712 : CertTree := (.branch false t16400 [(1,t16401),(2,t16402),(4,t16403),(5,t16404),(7,t16405)])
theorem t5712_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,2,0,4,5] [] [] t5712 = true := by
  dsimp only [t5712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16400_ok,t16401_ok,t16402_ok,t16403_ok,t16404_ok,t16405_ok]
  decide +kernel
def t5711 : CertTree := (.dual 10004 [(78,p 0x2a5292294814a3954c929069a2882),(310,p 0x2a5292294814a3933c62905922082),(620,p 0x2a5292294814a3933462905922082),(310,p 0x2a5292294814a3913462905922082),(232,p 0x15294914a40d34629048a1082),(698,p 0x54a524529034b14a40a1082),(1861,p 0x5294)] [])
theorem t5711_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,2,5,4,0] [] [] t5711 = true := by
  decide +kernel
def t5710 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c72906922082),(1,p 0x294a0a1082)] [])
theorem t5710_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,2,0,4,0] [] [] t5710 = true := by
  decide +kernel
def t5709 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e62873105962082),(666,p 0x2a529254a41c88e62873105922082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t5709_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,2,0,4,0] [] [] t5709 = true := by
  decide +kernel
def t5708 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t5708_ok : checkTreeNode 11 72 6 [3,0,5,1,0,0,2,0,4,0] [] [] t5708 = true := by
  decide +kernel
def t5707 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c99e39482c518820c2),(666,p 0x2a529254a41c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t5707_ok : checkTreeNode 11 72 6 [3,5,0,1,0,0,2,0,4,0] [] [] t5707 = true := by
  decide +kernel
def t5706 : CertTree := (.dual 30 [(1,p 0x54a524a9483954472906962882),(2,p 0x54a524a9483913c62905922082),(2,p 0x15294914840f34529038e1882),(1,p 0xa94a48d14a50a1082),(9,p 0x5294)] [])
theorem t5706_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,2,0,4,0] [5] [] t5706 = true := by
  decide +kernel
def t5705 : CertTree := (.branch false t16394 [(2,t16395),(4,t16396),(5,t16397),(7,t16398),(8,t16399)])
theorem t5705_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,2,0,0,5] [] [] t5705 = true := by
  dsimp only [t5705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16394_ok,t16395_ok,t16396_ok,t16397_ok,t16398_ok,t16399_ok]
  decide +kernel
def t5704 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c99e39482c518820c2),(666,p 0x2a529254a41c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t5704_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,2,0,5,0] [] [] t5704 = true := by
  decide +kernel
def t5703 : CertTree := (.conflictDup 0 2 6 8)
theorem t5703_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,2,5,0,0] [] [] t5703 = true := by
  decide +kernel
def t5702 : CertTree := (.conflictDup 0 2 5 7)
theorem t5702_ok : checkTreeNode 11 72 6 [3,4,0,1,0,5,2,0,0,0] [] [] t5702 = true := by
  decide +kernel
def t5701 : CertTree := (.dual 10000 [(909,p 0x2aaaa520e448314398834618828c2),(909,p 0x154c8420318c),(1818,p 0xaa64210),(1819,p 0x2a4a52)] [])
theorem t5701_ok : checkTreeNode 11 72 6 [3,4,0,1,5,0,2,0,0,0] [] [] t5701 = true := by
  decide +kernel
def t5700 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t5700_ok : checkTreeNode 11 72 6 [3,4,5,1,0,0,2,0,0,0] [] [] t5700 = true := by
  decide +kernel
def t5699 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t5699_ok : checkTreeNode 11 72 6 [3,4,0,1,0,0,2,0,0,0] [5] [] t5699 = true := by
  decide +kernel
def t1553 : CertTree := (.branch false t5713 [(1,t5714),(2,t5715),(4,t5716),(5,t5717),(7,t5718),(8,t5719)])
theorem t1553_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,2,0,0,4] [] [] t1553 = true := by
  dsimp only [t1553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5713_ok,t5714_ok,t5715_ok,t5716_ok,t5717_ok,t5718_ok,t5719_ok]
  decide +kernel
def t1552 : CertTree := (.branch false t5706 [(1,t5707),(2,t5708),(4,t5709),(5,t5710),(7,t5711),(9,t5712)])
theorem t1552_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,2,0,4,0] [] [] t1552 = true := by
  dsimp only [t1552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5706_ok,t5707_ok,t5708_ok,t5709_ok,t5710_ok,t5711_ok,t5712_ok]
  decide +kernel
def t1551 : CertTree := (.dual 10003 [(490,p 0x55529281493934472905922082),(883,p 0x55529281493913c62905922082),(98,p 0x55529281493912c529048e1882),(588,p 0x2a4a5214a50a1082),(98,p 0x1525290a1082),(3431,p 0x5294)] [])
theorem t1551_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,2,4,0,0] [] [] t1551 = true := by
  decide +kernel
def t1550 : CertTree := (.dual 8 [(1,p 0x55554a41c4a0c3c72906922082),(1,p 0x1525290a1082)] [])
theorem t1550_ok : checkTreeNode 11 72 5 [3,0,0,1,0,4,2,0,0,0] [] [] t1550 = true := by
  decide +kernel
def t1549 : CertTree := (.dual 10003 [(526,p 0x55554a41c99062883106962882),(527,p 0x55554a41c89062873105962882),(526,p 0x55321080a1082),(263,p 0x1525290a1082),(2369,p 0x2a4a52),(2631,p 0x5294)] [])
theorem t1549_ok : checkTreeNode 11 72 5 [3,0,0,1,4,0,2,0,0,0] [] [] t1549 = true := by
  decide +kernel
def t1548 : CertTree := (.dual 10000 [(263,p 0x55554a41c99e39481ca3162882),(921,p 0x55554a41c89a314818a3122082),(132,p 0x55554941c79a314818a3122082),(263,p 0x5554c841c796294814a3122082),(658,p 0x5494a4318c),(526,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t1548_ok : checkTreeNode 11 72 5 [3,0,4,1,0,0,2,0,0,0] [] [] t1548 = true := by
  decide +kernel
def t1547 : CertTree := (.branch false t5699 [(2,t5700),(4,t5701),(5,t5702),(7,t5703),(8,t5704),(9,t5705)])
theorem t1547_ok : checkTreeNode 11 72 5 [3,4,0,1,0,0,2,0,0,0] [] [] t1547 = true := by
  dsimp only [t1547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5699_ok,t5700_ok,t5701_ok,t5702_ok,t5703_ok,t5704_ok,t5705_ok]
  decide +kernel
def t1546 : CertTree := (.dual 30 [(1,p 0xaaaa9483954472906962882),(2,p 0xaaaa9483913c62905922082),(2,p 0x2aa94840f34529038e1882),(1,p 0xa94948d14a50a1082),(9,p 0x5294)] [])
theorem t1546_ok : checkTreeNode 11 72 5 [3,0,0,1,0,0,2,0,0,0] [4] [] t1546 = true := by
  decide +kernel
def t291 : CertTree := (.dual 9999 [(667,p 0xa94a49529072678e520b2c9),(666,p 0xa94a49529072278e520b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t291_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,2,0,3,0] [] [] t291 = true := by
  decide +kernel
def t290 : CertTree := (.dual 10001 [(263,p 0xaaa525029272a88e520d2cb),(1053,p 0xaaa525029272278c520b249),(789,p 0x1529291a294a145),(2895,p 0x14a503)] [])
theorem t290_ok : checkTreeNode 11 72 4 [0,0,0,1,0,0,2,3,0,0] [] [] t290 = true := by
  decide +kernel
def t289 : CertTree := (.dual 10001 [(159,p 0xaaaa94838a41878e520f3cf),(952,p 0xaaaa94838a41878e520d249),(1111,p 0x2a4a52145),(2857,p 0x14a503)] [])
theorem t289_ok : checkTreeNode 11 72 4 [0,0,0,1,0,3,2,0,0,0] [] [] t289 = true := by
  decide +kernel
def t288 : CertTree := (.dual 50 [(2,p 0xaaaa94839524c512620d34b),(1,p 0xaaaa9483911cc50e620d2cb),(2,p 0xaaaa94838f1cc50e620b2cb),(3,p 0xaaa4210143),(2,p 0xaa64210143),(3,p 0x2a4a52143),(17,p 0x14a503)] [])
theorem t288_ok : checkTreeNode 11 72 4 [0,0,0,1,3,0,2,0,0,0] [] [] t288 = true := by
  decide +kernel
def t287 : CertTree := (.dual 10003 [(53,p 0xaaaa9483933c7290394634d),(263,p 0xaaaa9483913c62903146249),(947,p 0xaaaa9483913c62902946249),(53,p 0xaaaa9283913c62902946249),(263,p 0x2aa94840f3462902946249),(158,p 0x1529291a294a145),(316,p 0x1525290c6303),(2947,p 0x14a503)] [])
theorem t287_ok : checkTreeNode 11 72 4 [0,0,3,1,0,0,2,0,0,0] [] [] t287 = true := by
  decide +kernel
def t286 : CertTree := (.dual 9999 [(667,p 0xaaaa9483933c729058a3109),(666,p 0xaaaa9483913c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t286_ok : checkTreeNode 11 72 4 [0,3,0,1,0,0,2,0,0,0] [] [] t286 = true := by
  decide +kernel
def t285 : CertTree := (.branch false t1546 [(1,t1547),(2,t1548),(4,t1549),(5,t1550),(7,t1551),(8,t1552),(9,t1553)])
theorem t285_ok : checkTreeNode 11 72 4 [3,0,0,1,0,0,2,0,0,0] [] [] t285 = true := by
  dsimp only [t285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1546_ok,t1547_ok,t1548_ok,t1549_ok,t1550_ok,t1551_ok,t1552_ok,t1553_ok]
  decide +kernel
end Pure11L72
