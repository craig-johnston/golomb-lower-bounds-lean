import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219086 : CertTree := (.conflictDup 1 4 7 9)
theorem t219086_ok : checkTreeNode 11 72 14 [5,7,9,1,0,3,8,13,4,2] [] [] t219086 = true := by
  decide +kernel
def t219085 : CertTree := (.conflictDup 1 3 4 6)
theorem t219085_ok : checkTreeNode 11 72 14 [5,7,9,1,13,3,8,0,4,2] [] [] t219085 = true := by
  decide +kernel
def t219084 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t219084_ok : checkTreeNode 11 72 14 [5,7,9,1,0,3,8,0,4,2] [13] [] t219084 = true := by
  decide +kernel
def t205501 : CertTree := (.conflictDup 0 3 6 9)
theorem t205501_ok : checkTreeNode 11 72 13 [5,10,8,1,0,3,12,7,4,2] [] [] t205501 = true := by
  decide +kernel
def t205500 : CertTree := (.conflictDup 3 5 7 10)
theorem t205500_ok : checkTreeNode 11 72 13 [5,10,8,1,12,3,0,7,4,2] [] [] t205500 = true := by
  decide +kernel
def t205499 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t205499_ok : checkTreeNode 11 72 13 [5,10,8,1,0,3,0,7,4,2] [12] [] t205499 = true := by
  decide +kernel
def t205498 : CertTree := (.branch false t219084 [(4,t219085),(7,t219086)])
theorem t205498_ok : checkTreeNode 11 72 13 [5,7,9,1,0,3,8,0,4,2] [] [] t205498 = true := by
  dsimp only [t205498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219084_ok,t219085_ok,t219086_ok]
  decide +kernel
def t180502 : CertTree := (.branch false t205499 [(4,t205500),(6,t205501)])
theorem t180502_ok : checkTreeNode 11 72 12 [5,10,8,1,0,3,0,7,4,2] [] [] t180502 = true := by
  dsimp only [t180502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205499_ok,t205500_ok,t205501_ok]
  decide +kernel
def t180501 : CertTree := (.conflictDup 1 3 7 10)
theorem t180501_ok : checkTreeNode 11 72 12 [5,10,7,1,0,3,9,11,4,2] [] [] t180501 = true := by
  decide +kernel
def t180500 : CertTree := (.conflictDup 3 5 5 7)
theorem t180500_ok : checkTreeNode 11 72 12 [5,10,7,1,11,3,9,0,4,2] [] [] t180500 = true := by
  decide +kernel
def t180499 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180499_ok : checkTreeNode 11 72 12 [5,10,7,1,0,3,9,0,4,2] [11] [] t180499 = true := by
  decide +kernel
def t180498 : CertTree := (.conflictDup 1 4 7 10)
theorem t180498_ok : checkTreeNode 11 72 12 [5,9,7,1,0,3,10,11,4,2] [] [] t180498 = true := by
  decide +kernel
def t180497 : CertTree := (.conflictDup 0 2 4 6)
theorem t180497_ok : checkTreeNode 11 72 12 [5,9,7,1,11,3,10,0,4,2] [] [] t180497 = true := by
  decide +kernel
def t180496 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180496_ok : checkTreeNode 11 72 12 [5,9,7,1,0,3,10,0,4,2] [11] [] t180496 = true := by
  decide +kernel
def t180495 : CertTree := (.advance 0 2 t205498)
theorem t180495_ok : checkTreeNode 11 72 12 [5,7,9,1,0,3,8,0,4,2] [] [] t180495 = true := by
  dsimp only [t180495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205498_ok]
  decide +kernel
def t180494 : CertTree := (.conflictDup 1 3 7 9)
theorem t180494_ok : checkTreeNode 11 72 12 [5,7,8,1,0,3,10,11,4,2] [] [] t180494 = true := by
  decide +kernel
def t180493 : CertTree := (.conflictDup 1 3 3 6)
theorem t180493_ok : checkTreeNode 11 72 12 [5,7,8,1,11,3,10,0,4,2] [] [] t180493 = true := by
  decide +kernel
def t180492 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t180492_ok : checkTreeNode 11 72 12 [5,7,8,1,0,3,10,0,4,2] [11] [] t180492 = true := by
  decide +kernel
def t146846 : CertTree := (.conflictDup 0 2 6 8)
theorem t146846_ok : checkTreeNode 11 72 11 [7,8,0,1,0,3,10,5,4,2] [] [] t146846 = true := by
  decide +kernel
def t146845 : CertTree := (.conflictDup 3 5 7 10)
theorem t146845_ok : checkTreeNode 11 72 11 [7,8,0,1,10,3,0,5,4,2] [] [] t146845 = true := by
  decide +kernel
def t146844 : CertTree := (.conflictDup 2 4 7 10)
theorem t146844_ok : checkTreeNode 11 72 11 [7,8,10,1,0,3,0,5,4,2] [] [] t146844 = true := by
  decide +kernel
def t146843 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t146843_ok : checkTreeNode 11 72 11 [7,8,0,1,0,3,0,5,4,2] [10] [] t146843 = true := by
  decide +kernel
def t146842 : CertTree := (.conflictDup 1 4 7 9)
theorem t146842_ok : checkTreeNode 11 72 11 [7,5,8,1,0,3,0,10,4,2] [] [] t146842 = true := by
  decide +kernel
def t146841 : CertTree := (.conflictDup 1 3 5 7)
theorem t146841_ok : checkTreeNode 11 72 11 [7,5,8,1,0,3,10,0,4,2] [] [] t146841 = true := by
  decide +kernel
def t146840 : CertTree := (.conflictDup 1 3 4 6)
theorem t146840_ok : checkTreeNode 11 72 11 [7,5,8,1,10,3,0,0,4,2] [] [] t146840 = true := by
  decide +kernel
def t146839 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146839_ok : checkTreeNode 11 72 11 [7,5,8,1,0,3,0,0,4,2] [10] [] t146839 = true := by
  decide +kernel
def t146838 : CertTree := (.conflictDup 5 7 7 10)
theorem t146838_ok : checkTreeNode 11 72 11 [5,0,8,1,0,3,10,7,4,2] [] [] t146838 = true := by
  decide +kernel
def t146837 : CertTree := (.conflictDup 4 6 7 10)
theorem t146837_ok : checkTreeNode 11 72 11 [5,0,8,1,10,3,0,7,4,2] [] [] t146837 = true := by
  decide +kernel
def t146836 : CertTree := (.advance 7 9 t180502)
theorem t146836_ok : checkTreeNode 11 72 11 [5,10,8,1,0,3,0,7,4,2] [] [] t146836 = true := by
  dsimp only [t146836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180502_ok]
  decide +kernel
def t146835 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146835_ok : checkTreeNode 11 72 11 [5,0,8,1,0,3,0,7,4,2] [10] [] t146835 = true := by
  decide +kernel
def t146834 : CertTree := (.conflictDup 5 7 7 9)
theorem t146834_ok : checkTreeNode 11 72 11 [5,0,7,1,0,3,10,9,4,2] [] [] t146834 = true := by
  decide +kernel
def t146833 : CertTree := (.conflictDup 4 6 7 9)
theorem t146833_ok : checkTreeNode 11 72 11 [5,0,7,1,10,3,0,9,4,2] [] [] t146833 = true := by
  decide +kernel
def t146832 : CertTree := (.conflictDup 0 2 7 10)
theorem t146832_ok : checkTreeNode 11 72 11 [5,10,7,1,0,3,0,9,4,2] [] [] t146832 = true := by
  decide +kernel
def t146831 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t146831_ok : checkTreeNode 11 72 11 [5,0,7,1,0,3,0,9,4,2] [10] [] t146831 = true := by
  decide +kernel
def t146830 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t146830_ok : checkTreeNode 11 72 11 [5,0,7,1,0,3,9,10,4,2] [] [] t146830 = true := by
  decide +kernel
def t146829 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t146829_ok : checkTreeNode 11 72 11 [5,0,7,1,10,3,9,0,4,2] [] [] t146829 = true := by
  decide +kernel
def t146828 : CertTree := (.branch false t180499 [(4,t180500),(7,t180501)])
theorem t146828_ok : checkTreeNode 11 72 11 [5,10,7,1,0,3,9,0,4,2] [] [] t146828 = true := by
  dsimp only [t146828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180499_ok,t180500_ok,t180501_ok]
  decide +kernel
def t146827 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t146827_ok : checkTreeNode 11 72 11 [5,0,7,1,0,3,9,0,4,2] [10] [] t146827 = true := by
  decide +kernel
def t146826 : CertTree := (.conflictDup 1 3 7 10)
theorem t146826_ok : checkTreeNode 11 72 11 [5,9,7,1,0,3,0,10,4,2] [] [] t146826 = true := by
  decide +kernel
def t146825 : CertTree := (.branch false t180496 [(4,t180497),(7,t180498)])
theorem t146825_ok : checkTreeNode 11 72 11 [5,9,7,1,0,3,10,0,4,2] [] [] t146825 = true := by
  dsimp only [t146825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180496_ok,t180497_ok,t180498_ok]
  decide +kernel
def t146824 : CertTree := (.conflictDup 0 2 3 6)
theorem t146824_ok : checkTreeNode 11 72 11 [5,9,7,1,10,3,0,0,4,2] [] [] t146824 = true := by
  decide +kernel
def t146823 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146823_ok : checkTreeNode 11 72 11 [5,9,7,1,0,3,0,0,4,2] [10] [] t146823 = true := by
  decide +kernel
def t146822 : CertTree := (.advance 5 7 t180495)
theorem t146822_ok : checkTreeNode 11 72 11 [5,7,9,1,0,3,8,0,4,2] [] [] t146822 = true := by
  dsimp only [t146822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180495_ok]
  decide +kernel
def t146821 : CertTree := (.conflictDup 1 4 7 10)
theorem t146821_ok : checkTreeNode 11 72 11 [5,7,8,1,0,3,0,10,4,2] [] [] t146821 = true := by
  decide +kernel
def t146820 : CertTree := (.branch false t180492 [(4,t180493),(7,t180494)])
theorem t146820_ok : checkTreeNode 11 72 11 [5,7,8,1,0,3,10,0,4,2] [] [] t146820 = true := by
  dsimp only [t146820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180492_ok,t180493_ok,t180494_ok]
  decide +kernel
def t146819 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t146819_ok : checkTreeNode 11 72 11 [5,7,8,1,10,3,0,0,4,2] [] [] t146819 = true := by
  decide +kernel
def t146818 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t146818_ok : checkTreeNode 11 72 11 [5,7,8,1,0,3,0,0,4,2] [10] [] t146818 = true := by
  decide +kernel
def t107630 : CertTree := (.branch false t146843 [(2,t146844),(4,t146845),(6,t146846)])
theorem t107630_ok : checkTreeNode 11 72 10 [7,8,0,1,0,3,0,5,4,2] [] [] t107630 = true := by
  dsimp only [t107630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146843_ok,t146844_ok,t146845_ok,t146846_ok]
  decide +kernel
def t107629 : CertTree := (.branch false t146839 [(4,t146840),(6,t146841),(7,t146842)])
theorem t107629_ok : checkTreeNode 11 72 10 [7,5,8,1,0,3,0,0,4,2] [] [] t107629 = true := by
  dsimp only [t107629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146839_ok,t146840_ok,t146841_ok,t146842_ok]
  decide +kernel
def t107628 : CertTree := (.branch false t146835 [(1,t146836),(4,t146837),(6,t146838)])
theorem t107628_ok : checkTreeNode 11 72 10 [5,0,8,1,0,3,0,7,4,2] [] [] t107628 = true := by
  dsimp only [t107628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146835_ok,t146836_ok,t146837_ok,t146838_ok]
  decide +kernel
def t107627 : CertTree := (.conflictDup 0 2 7 9)
theorem t107627_ok : checkTreeNode 11 72 10 [5,8,0,1,0,3,7,9,4,2] [] [] t107627 = true := by
  decide +kernel
def t107626 : CertTree := (.conflictDup 3 5 5 7)
theorem t107626_ok : checkTreeNode 11 72 10 [5,8,0,1,9,3,7,0,4,2] [] [] t107626 = true := by
  decide +kernel
def t107625 : CertTree := (.conflictDup 2 4 5 7)
theorem t107625_ok : checkTreeNode 11 72 10 [5,8,9,1,0,3,7,0,4,2] [] [] t107625 = true := by
  decide +kernel
def t107624 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107624_ok : checkTreeNode 11 72 10 [5,8,0,1,0,3,7,0,4,2] [9] [] t107624 = true := by
  decide +kernel
def t107623 : CertTree := (.branch false t146831 [(1,t146832),(4,t146833),(6,t146834)])
theorem t107623_ok : checkTreeNode 11 72 10 [5,0,7,1,0,3,0,9,4,2] [] [] t107623 = true := by
  dsimp only [t107623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146831_ok,t146832_ok,t146833_ok,t146834_ok]
  decide +kernel
def t107622 : CertTree := (.branch false t146827 [(1,t146828),(4,t146829),(7,t146830)])
theorem t107622_ok : checkTreeNode 11 72 10 [5,0,7,1,0,3,9,0,4,2] [] [] t107622 = true := by
  dsimp only [t107622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146827_ok,t146828_ok,t146829_ok,t146830_ok]
  decide +kernel
def t107621 : CertTree := (.dual 2 [(1,p 0x4cf1ce60a1082)] [])
theorem t107621_ok : checkTreeNode 11 72 10 [5,0,7,1,9,3,0,0,4,2] [] [] t107621 = true := by
  decide +kernel
def t107620 : CertTree := (.branch false t146823 [(4,t146824),(6,t146825),(7,t146826)])
theorem t107620_ok : checkTreeNode 11 72 10 [5,9,7,1,0,3,0,0,4,2] [] [] t107620 = true := by
  dsimp only [t107620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146823_ok,t146824_ok,t146825_ok,t146826_ok]
  decide +kernel
def t107619 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t107619_ok : checkTreeNode 11 72 10 [5,0,7,1,0,3,0,0,4,2] [9] [] t107619 = true := by
  decide +kernel
def t107618 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107618_ok : checkTreeNode 11 72 10 [5,7,0,1,0,3,8,9,4,2] [] [] t107618 = true := by
  decide +kernel
def t107617 : CertTree := (.conflictDup 0 2 4 6)
theorem t107617_ok : checkTreeNode 11 72 10 [5,7,0,1,9,3,8,0,4,2] [] [] t107617 = true := by
  decide +kernel
def t107616 : CertTree := (.advance 2 4 t146822)
theorem t107616_ok : checkTreeNode 11 72 10 [5,7,9,1,0,3,8,0,4,2] [] [] t107616 = true := by
  dsimp only [t107616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146822_ok]
  decide +kernel
def t107615 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107615_ok : checkTreeNode 11 72 10 [5,7,0,1,0,3,8,0,4,2] [9] [] t107615 = true := by
  decide +kernel
def t107614 : CertTree := (.branch false t146818 [(4,t146819),(6,t146820),(7,t146821)])
theorem t107614_ok : checkTreeNode 11 72 10 [5,7,8,1,0,3,0,0,4,2] [] [] t107614 = true := by
  dsimp only [t107614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146818_ok,t146819_ok,t146820_ok,t146821_ok]
  decide +kernel
def t68215 : CertTree := (.conflictDup 5 7 7 10)
theorem t68215_ok : checkTreeNode 11 72 9 [7,0,0,1,0,3,8,5,4,2] [] [] t68215 = true := by
  decide +kernel
def t68214 : CertTree := (.conflictDup 4 6 7 10)
theorem t68214_ok : checkTreeNode 11 72 9 [7,0,0,1,8,3,0,5,4,2] [] [] t68214 = true := by
  decide +kernel
def t68213 : CertTree := (.conflictDup 2 4 7 9)
theorem t68213_ok : checkTreeNode 11 72 9 [7,0,8,1,0,3,0,5,4,2] [] [] t68213 = true := by
  decide +kernel
def t68212 : CertTree := (.advance 7 9 t107630)
theorem t68212_ok : checkTreeNode 11 72 9 [7,8,0,1,0,3,0,5,4,2] [] [] t68212 = true := by
  dsimp only [t68212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107630_ok]
  decide +kernel
def t68211 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68211_ok : checkTreeNode 11 72 9 [7,0,0,1,0,3,0,5,4,2] [8] [] t68211 = true := by
  decide +kernel
def t68210 : CertTree := (.conflictDup 5 7 7 9)
theorem t68210_ok : checkTreeNode 11 72 9 [0,5,0,1,0,3,8,7,4,2] [] [] t68210 = true := by
  decide +kernel
def t68209 : CertTree := (.conflictDup 4 6 7 9)
theorem t68209_ok : checkTreeNode 11 72 9 [0,5,0,1,8,3,0,7,4,2] [] [] t68209 = true := by
  decide +kernel
def t68208 : CertTree := (.conflictDup 1 3 7 10)
theorem t68208_ok : checkTreeNode 11 72 9 [0,5,8,1,0,3,0,7,4,2] [] [] t68208 = true := by
  decide +kernel
def t68207 : CertTree := (.conflictDup 0 2 7 10)
theorem t68207_ok : checkTreeNode 11 72 9 [8,5,0,1,0,3,0,7,4,2] [] [] t68207 = true := by
  decide +kernel
def t68206 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68206_ok : checkTreeNode 11 72 9 [0,5,0,1,0,3,0,7,4,2] [8] [] t68206 = true := by
  decide +kernel
def t68205 : CertTree := (.conflictDup 0 2 7 9)
theorem t68205_ok : checkTreeNode 11 72 9 [7,5,0,1,0,3,0,8,4,2] [] [] t68205 = true := by
  decide +kernel
def t68204 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834518820c2)] [])
theorem t68204_ok : checkTreeNode 11 72 9 [7,5,0,1,0,3,8,0,4,2] [] [] t68204 = true := by
  decide +kernel
def t68203 : CertTree := (.conflictDup 0 2 3 6)
theorem t68203_ok : checkTreeNode 11 72 9 [7,5,0,1,8,3,0,0,4,2] [] [] t68203 = true := by
  decide +kernel
def t68202 : CertTree := (.advance 2 4 t107629)
theorem t68202_ok : checkTreeNode 11 72 9 [7,5,8,1,0,3,0,0,4,2] [] [] t68202 = true := by
  dsimp only [t68202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107629_ok]
  decide +kernel
def t68201 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68201_ok : checkTreeNode 11 72 9 [7,5,0,1,0,3,0,0,4,2] [8] [] t68201 = true := by
  decide +kernel
def t68200 : CertTree := (.conflictDup 5 7 7 9)
theorem t68200_ok : checkTreeNode 11 72 9 [5,0,0,1,0,3,8,7,4,2] [] [] t68200 = true := by
  decide +kernel
def t68199 : CertTree := (.conflictDup 4 6 7 9)
theorem t68199_ok : checkTreeNode 11 72 9 [5,0,0,1,8,3,0,7,4,2] [] [] t68199 = true := by
  decide +kernel
def t68198 : CertTree := (.advance 2 4 t107628)
theorem t68198_ok : checkTreeNode 11 72 9 [5,0,8,1,0,3,0,7,4,2] [] [] t68198 = true := by
  dsimp only [t68198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107628_ok]
  decide +kernel
def t68197 : CertTree := (.conflictDup 0 2 7 10)
theorem t68197_ok : checkTreeNode 11 72 9 [5,8,0,1,0,3,0,7,4,2] [] [] t68197 = true := by
  decide +kernel
def t68196 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68196_ok : checkTreeNode 11 72 9 [5,0,0,1,0,3,0,7,4,2] [8] [] t68196 = true := by
  decide +kernel
def t68195 : CertTree := (.dual 16 [(2,p 0x3c62905922082),(1,p 0x34629048a1082),(2,p 0x1084)] [])
theorem t68195_ok : checkTreeNode 11 72 9 [5,0,0,1,0,3,7,8,4,2] [] [] t68195 = true := by
  decide +kernel
def t68194 : CertTree := (.dual 10006 [(152,p 0x2a520e290614828a41079a2882),(909,p 0xa9483884186962082),(1363,p 0x84201084)] [])
theorem t68194_ok : checkTreeNode 11 72 9 [5,0,0,1,8,3,7,0,4,2] [] [] t68194 = true := by
  decide +kernel
def t68193 : CertTree := (.dual 9 [(1,p 0x2a520e29061e39481ca3122082),(3,p 0x1084)] [])
theorem t68193_ok : checkTreeNode 11 72 9 [5,0,8,1,0,3,7,0,4,2] [] [] t68193 = true := by
  decide +kernel
def t68192 : CertTree := (.branch false t107624 [(2,t107625),(4,t107626),(7,t107627)])
theorem t68192_ok : checkTreeNode 11 72 9 [5,8,0,1,0,3,7,0,4,2] [] [] t68192 = true := by
  dsimp only [t68192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107624_ok,t107625_ok,t107626_ok,t107627_ok]
  decide +kernel
def t68191 : CertTree := (.dual 30 [(1,p 0x54a41c520c4472906962882),(2,p 0x54a41c420c3c62905922082),(2,p 0x521034529038e1882),(1,p 0x14a50a1082)] [])
theorem t68191_ok : checkTreeNode 11 72 9 [5,0,0,1,0,3,7,0,4,2] [8] [] t68191 = true := by
  decide +kernel
def t68190 : CertTree := (.branch false t107619 [(1,t107620),(4,t107621),(6,t107622),(7,t107623)])
theorem t68190_ok : checkTreeNode 11 72 9 [5,0,7,1,0,3,0,0,4,2] [] [] t68190 = true := by
  dsimp only [t68190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107619_ok,t107620_ok,t107621_ok,t107622_ok,t107623_ok]
  decide +kernel
def t68189 : CertTree := (.conflictDup 0 2 7 9)
theorem t68189_ok : checkTreeNode 11 72 9 [5,7,0,1,0,3,0,8,4,2] [] [] t68189 = true := by
  decide +kernel
def t68188 : CertTree := (.branch false t107615 [(2,t107616),(4,t107617),(7,t107618)])
theorem t68188_ok : checkTreeNode 11 72 9 [5,7,0,1,0,3,8,0,4,2] [] [] t68188 = true := by
  dsimp only [t68188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107615_ok,t107616_ok,t107617_ok,t107618_ok]
  decide +kernel
def t68187 : CertTree := (.conflictDup 0 2 3 6)
theorem t68187_ok : checkTreeNode 11 72 9 [5,7,0,1,8,3,0,0,4,2] [] [] t68187 = true := by
  decide +kernel
def t68186 : CertTree := (.advance 2 4 t107614)
theorem t68186_ok : checkTreeNode 11 72 9 [5,7,8,1,0,3,0,0,4,2] [] [] t68186 = true := by
  dsimp only [t68186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107614_ok]
  decide +kernel
def t68185 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68185_ok : checkTreeNode 11 72 9 [5,7,0,1,0,3,0,0,4,2] [8] [] t68185 = true := by
  decide +kernel
def t36629 : CertTree := (.dual 30 [(1,p 0x88e520d2cb),(2,p 0x78c520b249),(2,p 0x68a52071c7),(1,p 0x294a145),(9,p 0x3)] [])
theorem t36629_ok : checkTreeNode 11 72 8 [0,0,0,1,0,3,7,5,4,2] [] [] t36629 = true := by
  decide +kernel
def t36628 : CertTree := (.conflictDup 3 6 7 10)
theorem t36628_ok : checkTreeNode 11 72 8 [0,0,0,1,7,3,0,5,4,2] [] [] t36628 = true := by
  decide +kernel
def t36627 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c9290314634b),(310,p 0x2a49cc3c62902946249),(620,p 0x2a49cc3462902946249),(310,p 0x2a41cc3462902946249),(232,p 0x1ce71a3148145),(698,p 0x162948145),(1861,p 0x3)] [])
theorem t36627_ok : checkTreeNode 11 72 8 [0,0,7,1,0,3,0,5,4,2] [] [] t36627 = true := by
  decide +kernel
def t36626 : CertTree := (.dual 13 [(1,p 0x2a51cc3c729068a3109),(1,p 0x2239cc3462904883105)] [])
theorem t36626_ok : checkTreeNode 11 72 8 [0,7,0,1,0,3,0,5,4,2] [] [] t36626 = true := by
  decide +kernel
def t36625 : CertTree := (.branch false t68211 [(1,t68212),(2,t68213),(4,t68214),(6,t68215)])
theorem t36625_ok : checkTreeNode 11 72 8 [7,0,0,1,0,3,0,5,4,2] [] [] t36625 = true := by
  dsimp only [t36625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68211_ok,t68212_ok,t68213_ok,t68214_ok,t68215_ok]
  decide +kernel
def t36624 : CertTree := (.dual 30 [(1,p 0x54a39888e520d2cb),(2,p 0x54839878c520b249),(2,p 0x3c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t36624_ok : checkTreeNode 11 72 8 [0,0,0,1,0,3,0,5,4,2] [7] [] t36624 = true := by
  decide +kernel
def t36623 : CertTree := (.branch false t68206 [(0,t68207),(2,t68208),(4,t68209),(6,t68210)])
theorem t36623_ok : checkTreeNode 11 72 8 [0,5,0,1,0,3,0,7,4,2] [] [] t36623 = true := by
  dsimp only [t36623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68206_ok,t68207_ok,t68208_ok,t68209_ok,t68210_ok]
  decide +kernel
def t36622 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c729058a3109)] [])
theorem t36622_ok : checkTreeNode 11 72 8 [0,5,0,1,0,3,7,0,4,2] [] [] t36622 = true := by
  decide +kernel
def t36621 : CertTree := (.dual 10000 [(476,p 0x55528e614728a39078c310d),(953,p 0x153c73984883105),(5238,p 0x3)] [])
theorem t36621_ok : checkTreeNode 11 72 8 [0,5,0,1,7,3,0,0,4,2] [] [] t36621 = true := by
  decide +kernel
def t36620 : CertTree := (.dual 9999 [(833,p 0x55524e61e314818a30a5109),(417,p 0x2a990730d18a40c5189),(208,p 0x2a88e730d14a40a5189),(625,p 0xe7383),(3542,p 0x3)] [])
theorem t36620_ok : checkTreeNode 11 72 8 [0,5,7,1,0,3,0,0,4,2] [] [] t36620 = true := by
  decide +kernel
def t36619 : CertTree := (.branch false t68201 [(2,t68202),(4,t68203),(6,t68204),(7,t68205)])
theorem t36619_ok : checkTreeNode 11 72 8 [7,5,0,1,0,3,0,0,4,2] [] [] t36619 = true := by
  dsimp only [t36619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68201_ok,t68202_ok,t68203_ok,t68204_ok,t68205_ok]
  decide +kernel
def t36618 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36618_ok : checkTreeNode 11 72 8 [0,5,0,1,0,3,0,0,4,2] [7] [] t36618 = true := by
  decide +kernel
def t36617 : CertTree := (.branch false t68196 [(1,t68197),(2,t68198),(4,t68199),(6,t68200)])
theorem t36617_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,0,7,4,2] [] [] t36617 = true := by
  dsimp only [t36617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68196_ok,t68197_ok,t68198_ok,t68199_ok,t68200_ok]
  decide +kernel
def t36616 : CertTree := (.branch false t68191 [(1,t68192),(2,t68193),(4,t68194),(7,t68195)])
theorem t36616_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,7,0,4,2] [] [] t36616 = true := by
  dsimp only [t36616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68191_ok,t68192_ok,t68193_ok,t68194_ok,t68195_ok]
  decide +kernel
def t36615 : CertTree := (.dual 9999 [(357,p 0x55528e614728a39079a3082),(714,p 0x153c739848a1082),(1965,p 0x44739c48a1082),(535,p 0x111ce70a1082)] [])
theorem t36615_ok : checkTreeNode 11 72 8 [5,0,0,1,7,3,0,0,4,2] [] [] t36615 = true := by
  decide +kernel
def t36614 : CertTree := (.advance 2 4 t68190)
theorem t36614_ok : checkTreeNode 11 72 8 [5,0,7,1,0,3,0,0,4,2] [] [] t36614 = true := by
  dsimp only [t36614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68190_ok]
  decide +kernel
def t36613 : CertTree := (.branch false t68185 [(2,t68186),(4,t68187),(6,t68188),(7,t68189)])
theorem t36613_ok : checkTreeNode 11 72 8 [5,7,0,1,0,3,0,0,4,2] [] [] t36613 = true := by
  dsimp only [t36613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68185_ok,t68186_ok,t68187_ok,t68188_ok,t68189_ok]
  decide +kernel
def t36612 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t36612_ok : checkTreeNode 11 72 8 [5,0,0,1,0,3,0,0,4,2] [7] [] t36612 = true := by
  decide +kernel
def t17022 : CertTree := (.branch false t36624 [(0,t36625),(1,t36626),(2,t36627),(4,t36628),(6,t36629)])
theorem t17022_ok : checkTreeNode 11 72 7 [0,0,0,1,0,3,0,5,4,2] [] [] t17022 = true := by
  dsimp only [t17022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36624_ok,t36625_ok,t36626_ok,t36627_ok,t36628_ok,t36629_ok]
  decide +kernel
def t17021 : CertTree := (.branch false t36618 [(0,t36619),(2,t36620),(4,t36621),(6,t36622),(7,t36623)])
theorem t17021_ok : checkTreeNode 11 72 7 [0,5,0,1,0,3,0,0,4,2] [] [] t17021 = true := by
  dsimp only [t17021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36618_ok,t36619_ok,t36620_ok,t36621_ok,t36622_ok,t36623_ok]
  decide +kernel
def t17020 : CertTree := (.branch false t36612 [(1,t36613),(2,t36614),(4,t36615),(6,t36616),(7,t36617)])
theorem t17020_ok : checkTreeNode 11 72 7 [5,0,0,1,0,3,0,0,4,2] [] [] t17020 = true := by
  dsimp only [t17020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36612_ok,t36613_ok,t36614_ok,t36615_ok,t36616_ok,t36617_ok]
  decide +kernel
def t6015 : CertTree := (.advance 8 10 t17022)
theorem t6015_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,5,4,2] [] [] t6015 = true := by
  dsimp only [t6015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17022_ok]
  decide +kernel
def t6014 : CertTree := (.dual 9999 [(667,p 0xa94838941878e520b2c9),(666,p 0xa94838841878e520b249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t6014_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,5,0,4,2] [] [] t6014 = true := by
  decide +kernel
def t6013 : CertTree := (.conflictDup 3 5 8 10)
theorem t6013_ok : checkTreeNode 11 72 6 [0,0,0,1,5,3,0,0,4,2] [] [] t6013 = true := by
  decide +kernel
def t6012 : CertTree := (.conflictDup 2 4 8 10)
theorem t6012_ok : checkTreeNode 11 72 6 [0,0,5,1,0,3,0,0,4,2] [] [] t6012 = true := by
  decide +kernel
def t6011 : CertTree := (.advance 8 10 t17021)
theorem t6011_ok : checkTreeNode 11 72 6 [0,5,0,1,0,3,0,0,4,2] [] [] t6011 = true := by
  dsimp only [t6011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17021_ok]
  decide +kernel
def t6010 : CertTree := (.advance 8 10 t17020)
theorem t6010_ok : checkTreeNode 11 72 6 [5,0,0,1,0,3,0,0,4,2] [] [] t6010 = true := by
  dsimp only [t6010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17020_ok]
  decide +kernel
def t6009 : CertTree := (.dual 30 [(1,p 0x1554a39888e520d2cb),(2,p 0x1554839878c520b249),(2,p 0x153c739868a52071c7),(1,p 0x739c294a145),(9,p 0x3)] [])
theorem t6009_ok : checkTreeNode 11 72 6 [0,0,0,1,0,3,0,0,4,2] [5] [] t6009 = true := by
  decide +kernel
def t1659 : CertTree := (.dual 30 [(1,p 0x55529072a88e520d2cb),(2,p 0x55529072278c520b249),(2,p 0x1529081e68a52071c7),(1,p 0x29291a294a145),(9,p 0x3)] [])
theorem t1659_ok : checkTreeNode 11 72 5 [0,0,0,1,0,0,3,0,0,2] [4] [] t1659 = true := by
  decide +kernel
def t1658 : CertTree := (.branch false t6009 [(0,t6010),(1,t6011),(2,t6012),(4,t6013),(6,t6014),(7,t6015)])
theorem t1658_ok : checkTreeNode 11 72 5 [0,0,0,1,0,3,0,0,4,2] [] [] t1658 = true := by
  dsimp only [t1658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6009_ok,t6010_ok,t6011_ok,t6012_ok,t6013_ok,t6014_ok,t6015_ok]
  decide +kernel
end Pure11L72
