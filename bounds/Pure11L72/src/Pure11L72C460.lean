import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226468 : CertTree := (.conflictDup 2 5 6 9)
theorem t226468_ok : checkTreeNode 11 72 16 [1,6,15,4,5,12,14,2,8,3] [] [] t226468 = true := by
  decide +kernel
def t226467 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226467_ok : checkTreeNode 11 72 16 [1,6,0,4,5,12,14,2,8,3] [15] [] t226467 = true := by
  decide +kernel
def t226466 : CertTree := (.conflictDup 1 3 6 9)
theorem t226466_ok : checkTreeNode 11 72 16 [1,5,15,4,14,8,11,2,7,3] [] [] t226466 = true := by
  decide +kernel
def t226465 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226465_ok : checkTreeNode 11 72 16 [1,5,0,4,14,8,11,2,7,3] [15] [] t226465 = true := by
  decide +kernel
def t226464 : CertTree := (.conflictDup 1 3 6 10)
theorem t226464_ok : checkTreeNode 11 72 16 [1,5,15,4,12,14,7,2,8,3] [] [] t226464 = true := by
  decide +kernel
def t226463 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226463_ok : checkTreeNode 11 72 16 [1,5,0,4,12,14,7,2,8,3] [15] [] t226463 = true := by
  decide +kernel
def t226462 : CertTree := (.conflictDup 1 3 6 9)
theorem t226462_ok : checkTreeNode 11 72 16 [1,5,15,4,8,10,7,2,11,3] [] [] t226462 = true := by
  decide +kernel
def t226461 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226461_ok : checkTreeNode 11 72 16 [1,5,0,4,8,10,7,2,11,3] [15] [] t226461 = true := by
  decide +kernel
def t221725 : CertTree := (.dual 30 [(1,p 0x162882),(2,p 0x122082),(2,p 0xe1882),(1,p 0xa1082)] [])
theorem t221725_ok : checkTreeNode 11 72 15 [1,0,7,4,5,14,6,2,10,3] [] [] t221725 = true := by
  decide +kernel
def t221724 : CertTree := (.conflictDup 0 2 7 10)
theorem t221724_ok : checkTreeNode 11 72 15 [1,14,7,4,5,0,6,2,10,3] [] [] t221724 = true := by
  decide +kernel
def t221723 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t221723_ok : checkTreeNode 11 72 15 [1,0,7,4,5,0,6,2,10,3] [14] [] t221723 = true := by
  decide +kernel
def t221722 : CertTree := (.branch false t226467 [(2,t226468)])
theorem t221722_ok : checkTreeNode 11 72 15 [1,6,0,4,5,12,14,2,8,3] [] [] t221722 = true := by
  dsimp only [t221722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226467_ok,t226468_ok]
  decide +kernel
def t221721 : CertTree := (.conflictDup 0 3 3 6)
theorem t221721_ok : checkTreeNode 11 72 15 [1,6,14,4,5,12,0,2,8,3] [] [] t221721 = true := by
  decide +kernel
def t221720 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t221720_ok : checkTreeNode 11 72 15 [1,6,0,4,5,12,0,2,8,3] [14] [] t221720 = true := by
  decide +kernel
def t221719 : CertTree := (.conflictDup 1 5 6 10)
theorem t221719_ok : checkTreeNode 11 72 15 [1,6,12,4,5,0,14,2,8,3] [] [] t221719 = true := by
  decide +kernel
def t221718 : CertTree := (.conflictDup 0 3 4 6)
theorem t221718_ok : checkTreeNode 11 72 15 [1,6,12,4,5,14,0,2,8,3] [] [] t221718 = true := by
  decide +kernel
def t221717 : CertTree := (.dual 2 [(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t221717_ok : checkTreeNode 11 72 15 [1,6,12,4,5,0,0,2,8,3] [14] [] t221717 = true := by
  decide +kernel
def t221716 : CertTree := (.conflictDup 4 6 6 10)
theorem t221716_ok : checkTreeNode 11 72 15 [1,0,5,4,7,14,6,2,10,3] [] [] t221716 = true := by
  decide +kernel
def t221715 : CertTree := (.conflictDup 0 2 7 10)
theorem t221715_ok : checkTreeNode 11 72 15 [1,14,5,4,7,0,6,2,10,3] [] [] t221715 = true := by
  decide +kernel
def t221714 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t221714_ok : checkTreeNode 11 72 15 [1,0,5,4,7,0,6,2,10,3] [14] [] t221714 = true := by
  decide +kernel
def t221713 : CertTree := (.branch false t226465 [(2,t226466)])
theorem t221713_ok : checkTreeNode 11 72 15 [1,5,0,4,14,8,11,2,7,3] [] [] t221713 = true := by
  dsimp only [t221713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226465_ok,t226466_ok]
  decide +kernel
def t221712 : CertTree := (.conflictDup 1 4 6 10)
theorem t221712_ok : checkTreeNode 11 72 15 [1,5,14,4,0,8,11,2,7,3] [] [] t221712 = true := by
  decide +kernel
def t221711 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t221711_ok : checkTreeNode 11 72 15 [1,5,0,4,0,8,11,2,7,3] [14] [] t221711 = true := by
  decide +kernel
def t221710 : CertTree := (.branch false t226463 [(2,t226464)])
theorem t221710_ok : checkTreeNode 11 72 15 [1,5,0,4,12,14,7,2,8,3] [] [] t221710 = true := by
  dsimp only [t221710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226463_ok,t226464_ok]
  decide +kernel
def t221709 : CertTree := (.conflictDup 0 3 6 10)
theorem t221709_ok : checkTreeNode 11 72 15 [1,5,14,4,12,0,7,2,8,3] [] [] t221709 = true := by
  decide +kernel
def t221708 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t221708_ok : checkTreeNode 11 72 15 [1,5,0,4,12,0,7,2,8,3] [14] [] t221708 = true := by
  decide +kernel
def t221707 : CertTree := (.branch false t226461 [(2,t226462)])
theorem t221707_ok : checkTreeNode 11 72 15 [1,5,0,4,8,10,7,2,11,3] [] [] t221707 = true := by
  dsimp only [t221707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226461_ok,t226462_ok]
  decide +kernel
def t210780 : CertTree := (.branch false t221723 [(1,t221724),(5,t221725)])
theorem t210780_ok : checkTreeNode 11 72 14 [1,0,7,4,5,0,6,2,10,3] [] [] t210780 = true := by
  dsimp only [t210780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221723_ok,t221724_ok,t221725_ok]
  decide +kernel
def t210779 : CertTree := (.branch false t221720 [(2,t221721),(6,t221722)])
theorem t210779_ok : checkTreeNode 11 72 14 [1,6,0,4,5,12,0,2,8,3] [] [] t210779 = true := by
  dsimp only [t210779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221720_ok,t221721_ok,t221722_ok]
  decide +kernel
def t210778 : CertTree := (.branch false t221717 [(5,t221718),(6,t221719)])
theorem t210778_ok : checkTreeNode 11 72 14 [1,6,12,4,5,0,0,2,8,3] [] [] t210778 = true := by
  dsimp only [t210778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221717_ok,t221718_ok,t221719_ok]
  decide +kernel
def t210777 : CertTree := (.conflictDup 2 4 7 10)
theorem t210777_ok : checkTreeNode 11 72 14 [1,6,13,4,5,11,8,2,12,3] [] [] t210777 = true := by
  decide +kernel
def t210776 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t210776_ok : checkTreeNode 11 72 14 [1,6,0,4,5,11,8,2,12,3] [13] [] t210776 = true := by
  decide +kernel
def t210775 : CertTree := (.branch false t221714 [(1,t221715),(5,t221716)])
theorem t210775_ok : checkTreeNode 11 72 14 [1,0,5,4,7,0,6,2,10,3] [] [] t210775 = true := by
  dsimp only [t210775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221714_ok,t221715_ok,t221716_ok]
  decide +kernel
def t210774 : CertTree := (.branch false t221711 [(2,t221712),(4,t221713)])
theorem t210774_ok : checkTreeNode 11 72 14 [1,5,0,4,0,8,11,2,7,3] [] [] t210774 = true := by
  dsimp only [t210774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221711_ok,t221712_ok,t221713_ok]
  decide +kernel
def t210773 : CertTree := (.conflictDup 3 5 6 8)
theorem t210773_ok : checkTreeNode 11 72 14 [1,5,0,4,11,8,13,2,7,3] [] [] t210773 = true := by
  decide +kernel
def t210772 : CertTree := (.conflictDup 0 3 4 6)
theorem t210772_ok : checkTreeNode 11 72 14 [1,5,13,4,11,8,0,2,7,3] [] [] t210772 = true := by
  decide +kernel
def t210771 : CertTree := (.dual 6 [(1,p 0x2a41cc24418820c2)] [])
theorem t210771_ok : checkTreeNode 11 72 14 [1,5,0,4,11,8,0,2,7,3] [13] [] t210771 = true := by
  decide +kernel
def t210770 : CertTree := (.conflictDup 2 4 6 8)
theorem t210770_ok : checkTreeNode 11 72 14 [1,5,11,4,0,8,13,2,7,3] [] [] t210770 = true := by
  decide +kernel
def t210769 : CertTree := (.conflictDup 0 4 4 6)
theorem t210769_ok : checkTreeNode 11 72 14 [1,5,11,4,13,8,0,2,7,3] [] [] t210769 = true := by
  decide +kernel
def t210768 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t210768_ok : checkTreeNode 11 72 14 [1,5,11,4,0,8,0,2,7,3] [13] [] t210768 = true := by
  decide +kernel
def t210767 : CertTree := (.branch false t221708 [(2,t221709),(5,t221710)])
theorem t210767_ok : checkTreeNode 11 72 14 [1,5,0,4,12,0,7,2,8,3] [] [] t210767 = true := by
  dsimp only [t210767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221708_ok,t221709_ok,t221710_ok]
  decide +kernel
def t210766 : CertTree := (.advance 8 10 t221707)
theorem t210766_ok : checkTreeNode 11 72 14 [1,5,0,4,8,10,7,2,11,3] [] [] t210766 = true := by
  dsimp only [t210766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221707_ok]
  decide +kernel
def t210765 : CertTree := (.conflictDup 3 5 5 8)
theorem t210765_ok : checkTreeNode 11 72 14 [1,5,0,4,13,7,8,2,9,3] [] [] t210765 = true := by
  decide +kernel
def t210764 : CertTree := (.conflictDup 1 4 6 10)
theorem t210764_ok : checkTreeNode 11 72 14 [1,5,13,4,0,7,8,2,9,3] [] [] t210764 = true := by
  decide +kernel
def t210763 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t210763_ok : checkTreeNode 11 72 14 [1,5,0,4,0,7,8,2,9,3] [13] [] t210763 = true := by
  decide +kernel
def t189464 : CertTree := (.advance 8 10 t210780)
theorem t189464_ok : checkTreeNode 11 72 13 [1,0,7,4,5,0,6,2,10,3] [] [] t189464 = true := by
  dsimp only [t189464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210780_ok]
  decide +kernel
def t189463 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t189463_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,12,2,8,3] [] [] t189463 = true := by
  decide +kernel
def t189462 : CertTree := (.advance 7 10 t210779)
theorem t189462_ok : checkTreeNode 11 72 13 [1,6,0,4,5,12,0,2,8,3] [] [] t189462 = true := by
  dsimp only [t189462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210779_ok]
  decide +kernel
def t189461 : CertTree := (.advance 7 10 t210778)
theorem t189461_ok : checkTreeNode 11 72 13 [1,6,12,4,5,0,0,2,8,3] [] [] t189461 = true := by
  dsimp only [t189461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210778_ok]
  decide +kernel
def t189460 : CertTree := (.dual 8 [(1,p 0x1544731431882c418820c2),(1,p 0xf34631418c6)] [])
theorem t189460_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,0,2,8,3] [12] [] t189460 = true := by
  decide +kernel
def t189459 : CertTree := (.conflictDup 3 6 6 9)
theorem t189459_ok : checkTreeNode 11 72 13 [1,6,0,4,5,12,8,2,11,3] [] [] t189459 = true := by
  decide +kernel
def t189458 : CertTree := (.conflictDup 2 4 7 10)
theorem t189458_ok : checkTreeNode 11 72 13 [1,6,12,4,5,0,8,2,11,3] [] [] t189458 = true := by
  decide +kernel
def t189457 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t189457_ok : checkTreeNode 11 72 13 [1,6,0,4,5,0,8,2,11,3] [12] [] t189457 = true := by
  decide +kernel
def t189456 : CertTree := (.branch false t210776 [(2,t210777)])
theorem t189456_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,8,2,12,3] [] [] t189456 = true := by
  dsimp only [t189456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210776_ok,t210777_ok]
  decide +kernel
def t189455 : CertTree := (.conflictDup 2 5 5 8)
theorem t189455_ok : checkTreeNode 11 72 13 [1,6,12,4,5,11,8,2,0,3] [] [] t189455 = true := by
  decide +kernel
def t189454 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189454_ok : checkTreeNode 11 72 13 [1,6,0,4,5,11,8,2,0,3] [12] [] t189454 = true := by
  decide +kernel
def t189453 : CertTree := (.conflictDup 2 4 8 10)
theorem t189453_ok : checkTreeNode 11 72 13 [1,6,11,4,5,0,8,2,12,3] [] [] t189453 = true := by
  decide +kernel
def t189452 : CertTree := (.conflictDup 0 4 5 8)
theorem t189452_ok : checkTreeNode 11 72 13 [1,6,11,4,5,12,8,2,0,3] [] [] t189452 = true := by
  decide +kernel
def t189451 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t189451_ok : checkTreeNode 11 72 13 [1,6,11,4,5,0,8,2,0,3] [12] [] t189451 = true := by
  decide +kernel
def t189450 : CertTree := (.advance 8 10 t210775)
theorem t189450_ok : checkTreeNode 11 72 13 [1,0,5,4,7,0,6,2,10,3] [] [] t189450 = true := by
  dsimp only [t189450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210775_ok]
  decide +kernel
def t189449 : CertTree := (.advance 6 8 t210774)
theorem t189449_ok : checkTreeNode 11 72 13 [1,5,0,4,0,8,11,2,7,3] [] [] t189449 = true := by
  dsimp only [t189449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210774_ok]
  decide +kernel
def t189448 : CertTree := (.branch false t210771 [(2,t210772),(6,t210773)])
theorem t189448_ok : checkTreeNode 11 72 13 [1,5,0,4,11,8,0,2,7,3] [] [] t189448 = true := by
  dsimp only [t189448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210771_ok,t210772_ok,t210773_ok]
  decide +kernel
def t189447 : CertTree := (.branch false t210768 [(4,t210769),(6,t210770)])
theorem t189447_ok : checkTreeNode 11 72 13 [1,5,11,4,0,8,0,2,7,3] [] [] t189447 = true := by
  dsimp only [t189447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210768_ok,t210769_ok,t210770_ok]
  decide +kernel
def t189446 : CertTree := (.dual 10002 [(1667,p 0x1a294824418820c2),(5000,p 0x294a)] [])
theorem t189446_ok : checkTreeNode 11 72 13 [1,5,0,4,0,12,7,2,8,3] [] [] t189446 = true := by
  decide +kernel
def t189445 : CertTree := (.advance 7 10 t210767)
theorem t189445_ok : checkTreeNode 11 72 13 [1,5,0,4,12,0,7,2,8,3] [] [] t189445 = true := by
  dsimp only [t189445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210767_ok]
  decide +kernel
def t189444 : CertTree := (.conflictDup 1 3 6 9)
theorem t189444_ok : checkTreeNode 11 72 13 [1,5,12,4,0,0,7,2,8,3] [] [] t189444 = true := by
  decide +kernel
def t189443 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t189443_ok : checkTreeNode 11 72 13 [1,5,0,4,0,0,7,2,8,3] [12] [] t189443 = true := by
  decide +kernel
def t189442 : CertTree := (.advance 7 9 t210766)
theorem t189442_ok : checkTreeNode 11 72 13 [1,5,0,4,8,10,7,2,11,3] [] [] t189442 = true := by
  dsimp only [t189442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210766_ok]
  decide +kernel
def t189441 : CertTree := (.branch false t210763 [(2,t210764),(4,t210765)])
theorem t189441_ok : checkTreeNode 11 72 13 [1,5,0,4,0,7,8,2,9,3] [] [] t189441 = true := by
  dsimp only [t189441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210763_ok,t210764_ok,t210765_ok]
  decide +kernel
def t189440 : CertTree := (.conflictDup 5 7 7 10)
theorem t189440_ok : checkTreeNode 11 72 13 [1,5,0,4,7,9,8,2,12,3] [] [] t189440 = true := by
  decide +kernel
def t189439 : CertTree := (.conflictDup 1 3 5 7)
theorem t189439_ok : checkTreeNode 11 72 13 [1,5,12,4,7,9,8,2,0,3] [] [] t189439 = true := by
  decide +kernel
def t189438 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t189438_ok : checkTreeNode 11 72 13 [1,5,0,4,7,9,8,2,0,3] [12] [] t189438 = true := by
  decide +kernel
def t159363 : CertTree := (.advance 7 9 t189464)
theorem t159363_ok : checkTreeNode 11 72 12 [1,0,7,4,5,0,6,2,10,3] [] [] t159363 = true := by
  dsimp only [t159363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189464_ok]
  decide +kernel
def t159362 : CertTree := (.branch false t189460 [(2,t189461),(5,t189462),(6,t189463)])
theorem t159362_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,0,2,8,3] [] [] t159362 = true := by
  dsimp only [t159362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189460_ok,t189461_ok,t189462_ok,t189463_ok]
  decide +kernel
def t159361 : CertTree := (.branch false t189457 [(2,t189458),(5,t189459)])
theorem t159361_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,8,2,11,3] [] [] t159361 = true := by
  dsimp only [t159361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189457_ok,t189458_ok,t189459_ok]
  decide +kernel
def t159360 : CertTree := (.branch false t189454 [(2,t189455),(8,t189456)])
theorem t159360_ok : checkTreeNode 11 72 12 [1,6,0,4,5,11,8,2,0,3] [] [] t159360 = true := by
  dsimp only [t159360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189454_ok,t189455_ok,t189456_ok]
  decide +kernel
def t159359 : CertTree := (.branch false t189451 [(5,t189452),(8,t189453)])
theorem t159359_ok : checkTreeNode 11 72 12 [1,6,11,4,5,0,8,2,0,3] [] [] t159359 = true := by
  dsimp only [t159359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189451_ok,t189452_ok,t189453_ok]
  decide +kernel
def t159358 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t159358_ok : checkTreeNode 11 72 12 [1,6,0,4,5,0,8,2,0,3] [11] [] t159358 = true := by
  decide +kernel
def t159357 : CertTree := (.conflictDup 4 6 7 9)
theorem t159357_ok : checkTreeNode 11 72 12 [1,6,0,4,5,8,10,2,11,3] [] [] t159357 = true := by
  decide +kernel
def t159356 : CertTree := (.conflictDup 2 5 5 8)
theorem t159356_ok : checkTreeNode 11 72 12 [1,6,11,4,5,8,10,2,0,3] [] [] t159356 = true := by
  decide +kernel
def t159355 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159355_ok : checkTreeNode 11 72 12 [1,6,0,4,5,8,10,2,0,3] [11] [] t159355 = true := by
  decide +kernel
def t159354 : CertTree := (.advance 7 9 t189450)
theorem t159354_ok : checkTreeNode 11 72 12 [1,0,5,4,7,0,6,2,10,3] [] [] t159354 = true := by
  dsimp only [t159354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189450_ok]
  decide +kernel
def t159353 : CertTree := (.advance 7 10 t189449)
theorem t159353_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,11,2,7,3] [] [] t159353 = true := by
  dsimp only [t159353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189449_ok]
  decide +kernel
def t159352 : CertTree := (.advance 7 10 t189448)
theorem t159352_ok : checkTreeNode 11 72 12 [1,5,0,4,11,8,0,2,7,3] [] [] t159352 = true := by
  dsimp only [t159352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189448_ok]
  decide +kernel
def t159351 : CertTree := (.advance 7 10 t189447)
theorem t159351_ok : checkTreeNode 11 72 12 [1,5,11,4,0,8,0,2,7,3] [] [] t159351 = true := by
  dsimp only [t159351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189447_ok]
  decide +kernel
def t159350 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t159350_ok : checkTreeNode 11 72 12 [1,5,0,4,0,8,0,2,7,3] [11] [] t159350 = true := by
  decide +kernel
def t159349 : CertTree := (.branch false t189443 [(2,t189444),(4,t189445),(5,t189446)])
theorem t159349_ok : checkTreeNode 11 72 12 [1,5,0,4,0,0,7,2,8,3] [] [] t159349 = true := by
  dsimp only [t159349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189443_ok,t189444_ok,t189445_ok,t189446_ok]
  decide +kernel
def t159348 : CertTree := (.conflictDup 3 5 8 10)
theorem t159348_ok : checkTreeNode 11 72 12 [1,5,0,4,10,8,7,2,11,3] [] [] t159348 = true := by
  decide +kernel
def t159347 : CertTree := (.conflictDup 0 3 5 8)
theorem t159347_ok : checkTreeNode 11 72 12 [1,5,11,4,10,8,7,2,0,3] [] [] t159347 = true := by
  decide +kernel
def t159346 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159346_ok : checkTreeNode 11 72 12 [1,5,0,4,10,8,7,2,0,3] [11] [] t159346 = true := by
  decide +kernel
def t159345 : CertTree := (.advance 3 5 t189442)
theorem t159345_ok : checkTreeNode 11 72 12 [1,5,0,4,8,10,7,2,11,3] [] [] t159345 = true := by
  dsimp only [t159345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189442_ok]
  decide +kernel
def t159344 : CertTree := (.conflictDup 0 3 5 7)
theorem t159344_ok : checkTreeNode 11 72 12 [1,5,11,4,8,10,7,2,0,3] [] [] t159344 = true := by
  decide +kernel
def t159343 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159343_ok : checkTreeNode 11 72 12 [1,5,0,4,8,10,7,2,0,3] [11] [] t159343 = true := by
  decide +kernel
def t159342 : CertTree := (.conflictDup 2 4 8 10)
theorem t159342_ok : checkTreeNode 11 72 12 [1,5,10,4,8,0,7,2,11,3] [] [] t159342 = true := by
  decide +kernel
def t159341 : CertTree := (.conflictDup 0 4 5 8)
theorem t159341_ok : checkTreeNode 11 72 12 [1,5,10,4,8,11,7,2,0,3] [] [] t159341 = true := by
  decide +kernel
def t159340 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159340_ok : checkTreeNode 11 72 12 [1,5,10,4,8,0,7,2,0,3] [11] [] t159340 = true := by
  decide +kernel
def t159339 : CertTree := (.advance 8 10 t189441)
theorem t159339_ok : checkTreeNode 11 72 12 [1,5,0,4,0,7,8,2,9,3] [] [] t159339 = true := by
  dsimp only [t159339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189441_ok]
  decide +kernel
def t159338 : CertTree := (.conflictDup 4 6 7 10)
theorem t159338_ok : checkTreeNode 11 72 12 [1,5,0,4,9,7,8,2,11,3] [] [] t159338 = true := by
  decide +kernel
def t159337 : CertTree := (.conflictDup 0 3 5 8)
theorem t159337_ok : checkTreeNode 11 72 12 [1,5,11,4,9,7,8,2,0,3] [] [] t159337 = true := by
  decide +kernel
def t159336 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t159336_ok : checkTreeNode 11 72 12 [1,5,0,4,9,7,8,2,0,3] [11] [] t159336 = true := by
  decide +kernel
def t159335 : CertTree := (.branch false t189438 [(2,t189439),(8,t189440)])
theorem t159335_ok : checkTreeNode 11 72 12 [1,5,0,4,7,9,8,2,0,3] [] [] t159335 = true := by
  dsimp only [t159335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189438_ok,t189439_ok,t189440_ok]
  decide +kernel
def t122941 : CertTree := (.advance 2 4 t159363)
theorem t122941_ok : checkTreeNode 11 72 11 [1,0,7,4,5,0,6,2,10,3] [] [] t122941 = true := by
  dsimp only [t122941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159363_ok]
  decide +kernel
def t122940 : CertTree := (.conflictDup 2 5 5 7)
theorem t122940_ok : checkTreeNode 11 72 11 [1,0,7,4,5,10,6,2,0,3] [] [] t122940 = true := by
  decide +kernel
def t122939 : CertTree := (.conflictDup 0 2 2 4)
theorem t122939_ok : checkTreeNode 11 72 11 [1,10,7,4,5,0,6,2,0,3] [] [] t122939 = true := by
  decide +kernel
def t122938 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t122938_ok : checkTreeNode 11 72 11 [1,0,7,4,5,0,6,2,0,3] [10] [] t122938 = true := by
  decide +kernel
def t122937 : CertTree := (.conflictDup 3 6 7 10)
theorem t122937_ok : checkTreeNode 11 72 11 [1,7,0,4,5,6,0,2,10,3] [] [] t122937 = true := by
  decide +kernel
def t122936 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t122936_ok : checkTreeNode 11 72 11 [1,7,0,4,5,6,10,2,0,3] [] [] t122936 = true := by
  decide +kernel
def t122935 : CertTree := (.dual 8 [(1,p 0x2a525044839839ca),(1,p 0x1529282239cc)] [])
theorem t122935_ok : checkTreeNode 11 72 11 [1,7,10,4,5,6,0,2,0,3] [] [] t122935 = true := by
  decide +kernel
def t122934 : CertTree := (.dual 13 [(1,p 0x54a4a0a94730839439c834518828c2),(1,p 0x1529281e39cc1c318818c2)] [])
theorem t122934_ok : checkTreeNode 11 72 11 [1,7,0,4,5,6,0,2,0,3] [10] [] t122934 = true := by
  decide +kernel
def t122933 : CertTree := (.advance 8 10 t159362)
theorem t122933_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,0,2,8,3] [] [] t122933 = true := by
  dsimp only [t122933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159362_ok]
  decide +kernel
def t122932 : CertTree := (.branch false t159358 [(2,t159359),(5,t159360),(8,t159361)])
theorem t122932_ok : checkTreeNode 11 72 11 [1,6,0,4,5,0,8,2,0,3] [] [] t122932 = true := by
  dsimp only [t122932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159358_ok,t159359_ok,t159360_ok,t159361_ok]
  decide +kernel
def t122931 : CertTree := (.conflictDup 4 6 8 10)
theorem t122931_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,0,2,10,3] [] [] t122931 = true := by
  decide +kernel
def t122930 : CertTree := (.branch false t159355 [(2,t159356),(8,t159357)])
theorem t122930_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,10,2,0,3] [] [] t122930 = true := by
  dsimp only [t122930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159355_ok,t159356_ok,t159357_ok]
  decide +kernel
def t122929 : CertTree := (.conflictDup 0 3 3 6)
theorem t122929_ok : checkTreeNode 11 72 11 [1,6,10,4,5,8,0,2,0,3] [] [] t122929 = true := by
  decide +kernel
def t122928 : CertTree := (.dual 10002 [(370,p 0x54a4a0a92730839441c834618830c2),(618,p 0x54a4a0a90730739439c82c518828c2),(308,p 0x5494a039ce),(679,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t122928_ok : checkTreeNode 11 72 11 [1,6,0,4,5,8,0,2,0,3] [10] [] t122928 = true := by
  decide +kernel
def t122927 : CertTree := (.conflictDup 5 7 8 10)
theorem t122927_ok : checkTreeNode 11 72 11 [1,0,5,4,0,7,6,2,10,3] [] [] t122927 = true := by
  decide +kernel
def t122926 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t122926_ok : checkTreeNode 11 72 11 [1,0,5,4,10,7,6,2,0,3] [] [] t122926 = true := by
  decide +kernel
def t122925 : CertTree := (.conflictDup 1 3 5 8)
theorem t122925_ok : checkTreeNode 11 72 11 [1,10,5,4,0,7,6,2,0,3] [] [] t122925 = true := by
  decide +kernel
def t122924 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t122924_ok : checkTreeNode 11 72 11 [1,0,5,4,0,7,6,2,0,3] [10] [] t122924 = true := by
  decide +kernel
def t122923 : CertTree := (.advance 3 5 t159354)
theorem t122923_ok : checkTreeNode 11 72 11 [1,0,5,4,7,0,6,2,10,3] [] [] t122923 = true := by
  dsimp only [t122923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159354_ok]
  decide +kernel
def t122922 : CertTree := (.conflictDup 2 5 5 7)
theorem t122922_ok : checkTreeNode 11 72 11 [1,0,5,4,7,10,6,2,0,3] [] [] t122922 = true := by
  decide +kernel
def t122921 : CertTree := (.conflictDup 0 2 3 5)
theorem t122921_ok : checkTreeNode 11 72 11 [1,10,5,4,7,0,6,2,0,3] [] [] t122921 = true := by
  decide +kernel
def t122920 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t122920_ok : checkTreeNode 11 72 11 [1,0,5,4,7,0,6,2,0,3] [10] [] t122920 = true := by
  decide +kernel
def t122919 : CertTree := (.branch false t159350 [(2,t159351),(4,t159352),(6,t159353)])
theorem t122919_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,0,2,7,3] [] [] t122919 = true := by
  dsimp only [t122919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159350_ok,t159351_ok,t159352_ok,t159353_ok]
  decide +kernel
def t122918 : CertTree := (.advance 8 10 t159349)
theorem t122918_ok : checkTreeNode 11 72 11 [1,5,0,4,0,0,7,2,8,3] [] [] t122918 = true := by
  dsimp only [t122918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159349_ok]
  decide +kernel
def t122917 : CertTree := (.conflictDup 5 7 7 10)
theorem t122917_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,7,2,10,3] [] [] t122917 = true := by
  decide +kernel
def t122916 : CertTree := (.branch false t159346 [(2,t159347),(8,t159348)])
theorem t122916_ok : checkTreeNode 11 72 11 [1,5,0,4,10,8,7,2,0,3] [] [] t122916 = true := by
  dsimp only [t122916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159346_ok,t159347_ok,t159348_ok]
  decide +kernel
def t122915 : CertTree := (.conflictDup 1 3 5 7)
theorem t122915_ok : checkTreeNode 11 72 11 [1,5,10,4,0,8,7,2,0,3] [] [] t122915 = true := by
  decide +kernel
def t122914 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t122914_ok : checkTreeNode 11 72 11 [1,5,0,4,0,8,7,2,0,3] [10] [] t122914 = true := by
  decide +kernel
def t122913 : CertTree := (.conflictDup 3 5 7 9)
theorem t122913_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,7,2,10,3] [] [] t122913 = true := by
  decide +kernel
def t122912 : CertTree := (.branch false t159343 [(2,t159344),(8,t159345)])
theorem t122912_ok : checkTreeNode 11 72 11 [1,5,0,4,8,10,7,2,0,3] [] [] t122912 = true := by
  dsimp only [t122912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159343_ok,t159344_ok,t159345_ok]
  decide +kernel
def t122911 : CertTree := (.branch false t159340 [(5,t159341),(8,t159342)])
theorem t122911_ok : checkTreeNode 11 72 11 [1,5,10,4,8,0,7,2,0,3] [] [] t122911 = true := by
  dsimp only [t122911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159340_ok,t159341_ok,t159342_ok]
  decide +kernel
def t122910 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122910_ok : checkTreeNode 11 72 11 [1,5,0,4,8,0,7,2,0,3] [10] [] t122910 = true := by
  decide +kernel
def t122909 : CertTree := (.conflictDup 1 3 8 10)
theorem t122909_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,7,2,10,3] [] [] t122909 = true := by
  decide +kernel
def t122908 : CertTree := (.conflictDup 1 4 5 7)
theorem t122908_ok : checkTreeNode 11 72 11 [1,5,8,4,0,10,7,2,0,3] [] [] t122908 = true := by
  decide +kernel
def t122907 : CertTree := (.conflictDup 0 3 3 5)
theorem t122907_ok : checkTreeNode 11 72 11 [1,5,8,4,10,0,7,2,0,3] [] [] t122907 = true := by
  decide +kernel
def t122906 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122906_ok : checkTreeNode 11 72 11 [1,5,8,4,0,0,7,2,0,3] [10] [] t122906 = true := by
  decide +kernel
def t122905 : CertTree := (.advance 7 9 t159339)
theorem t122905_ok : checkTreeNode 11 72 11 [1,5,0,4,0,7,8,2,9,3] [] [] t122905 = true := by
  dsimp only [t122905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159339_ok]
  decide +kernel
def t122904 : CertTree := (.branch false t159336 [(2,t159337),(8,t159338)])
theorem t122904_ok : checkTreeNode 11 72 11 [1,5,0,4,9,7,8,2,0,3] [] [] t122904 = true := by
  dsimp only [t122904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159336_ok,t159337_ok,t159338_ok]
  decide +kernel
def t122903 : CertTree := (.conflictDup 4 6 7 10)
theorem t122903_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,9,2,10,3] [] [] t122903 = true := by
  decide +kernel
def t122902 : CertTree := (.conflictDup 0 3 5 7)
theorem t122902_ok : checkTreeNode 11 72 11 [1,5,10,4,8,7,9,2,0,3] [] [] t122902 = true := by
  decide +kernel
def t122901 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t122901_ok : checkTreeNode 11 72 11 [1,5,0,4,8,7,9,2,0,3] [10] [] t122901 = true := by
  decide +kernel
def t122900 : CertTree := (.advance 3 5 t159335)
theorem t122900_ok : checkTreeNode 11 72 11 [1,5,0,4,7,9,8,2,0,3] [] [] t122900 = true := by
  dsimp only [t122900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159335_ok]
  decide +kernel
def t84274 : CertTree := (.conflictDup 4 6 7 9)
theorem t84274_ok : checkTreeNode 11 72 10 [1,7,0,4,6,5,0,2,9,3] [] [] t84274 = true := by
  decide +kernel
def t84273 : CertTree := (.conflictDup 4 6 6 8)
theorem t84273_ok : checkTreeNode 11 72 10 [1,7,0,4,6,5,9,2,0,3] [] [] t84273 = true := by
  decide +kernel
def t84272 : CertTree := (.dual 16 [(2,p 0x2a525054839839ca),(1,p 0x1529281e39cc)] [])
theorem t84272_ok : checkTreeNode 11 72 10 [1,7,9,4,6,5,0,2,0,3] [] [] t84272 = true := by
  decide +kernel
def t84271 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84271_ok : checkTreeNode 11 72 10 [1,7,0,4,6,5,0,2,0,3] [9] [] t84271 = true := by
  decide +kernel
def t84270 : CertTree := (.conflictDup 6 8 8 10)
theorem t84270_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,9,2,8,3] [] [] t84270 = true := by
  decide +kernel
def t84269 : CertTree := (.conflictDup 3 5 7 10)
theorem t84269_ok : checkTreeNode 11 72 10 [1,6,0,4,9,5,0,2,8,3] [] [] t84269 = true := by
  decide +kernel
def t84268 : CertTree := (.conflictDup 2 4 7 10)
theorem t84268_ok : checkTreeNode 11 72 10 [1,6,9,4,0,5,0,2,8,3] [] [] t84268 = true := by
  decide +kernel
def t84267 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t84267_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,0,2,8,3] [9] [] t84267 = true := by
  decide +kernel
def t84266 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t84266_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,8,2,9,3] [] [] t84266 = true := by
  decide +kernel
def t84265 : CertTree := (.conflictDup 3 5 5 7)
theorem t84265_ok : checkTreeNode 11 72 10 [1,6,0,4,9,5,8,2,0,3] [] [] t84265 = true := by
  decide +kernel
def t84264 : CertTree := (.conflictDup 1 3 5 8)
theorem t84264_ok : checkTreeNode 11 72 10 [1,6,9,4,0,5,8,2,0,3] [] [] t84264 = true := by
  decide +kernel
def t84263 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t84263_ok : checkTreeNode 11 72 10 [1,6,0,4,0,5,8,2,0,3] [9] [] t84263 = true := by
  decide +kernel
def t84262 : CertTree := (.conflictDup 3 5 8 10)
theorem t84262_ok : checkTreeNode 11 72 10 [1,6,0,4,8,5,0,2,9,3] [] [] t84262 = true := by
  decide +kernel
def t84261 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t84261_ok : checkTreeNode 11 72 10 [1,6,0,4,8,5,9,2,0,3] [] [] t84261 = true := by
  decide +kernel
def t84260 : CertTree := (.conflictDup 2 4 4 6)
theorem t84260_ok : checkTreeNode 11 72 10 [1,6,9,4,8,5,0,2,0,3] [] [] t84260 = true := by
  decide +kernel
def t84259 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84259_ok : checkTreeNode 11 72 10 [1,6,0,4,8,5,0,2,0,3] [9] [] t84259 = true := by
  decide +kernel
def t84258 : CertTree := (.branch false t122938 [(1,t122939),(5,t122940),(8,t122941)])
theorem t84258_ok : checkTreeNode 11 72 10 [1,0,7,4,5,0,6,2,0,3] [] [] t84258 = true := by
  dsimp only [t84258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122938_ok,t122939_ok,t122940_ok,t122941_ok]
  decide +kernel
def t84257 : CertTree := (.branch false t122934 [(2,t122935),(6,t122936),(8,t122937)])
theorem t84257_ok : checkTreeNode 11 72 10 [1,7,0,4,5,6,0,2,0,3] [] [] t84257 = true := by
  dsimp only [t84257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122934_ok,t122935_ok,t122936_ok,t122937_ok]
  decide +kernel
def t84256 : CertTree := (.advance 7 9 t122933)
theorem t84256_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,0,2,8,3] [] [] t84256 = true := by
  dsimp only [t84256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122933_ok]
  decide +kernel
def t84255 : CertTree := (.advance 6 8 t122932)
theorem t84255_ok : checkTreeNode 11 72 10 [1,6,0,4,5,0,8,2,0,3] [] [] t84255 = true := by
  dsimp only [t84255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122932_ok]
  decide +kernel
def t84254 : CertTree := (.branch false t122928 [(2,t122929),(6,t122930),(8,t122931)])
theorem t84254_ok : checkTreeNode 11 72 10 [1,6,0,4,5,8,0,2,0,3] [] [] t84254 = true := by
  dsimp only [t84254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122928_ok,t122929_ok,t122930_ok,t122931_ok]
  decide +kernel
def t84253 : CertTree := (.branch false t122924 [(1,t122925),(4,t122926),(8,t122927)])
theorem t84253_ok : checkTreeNode 11 72 10 [1,0,5,4,0,7,6,2,0,3] [] [] t84253 = true := by
  dsimp only [t84253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122924_ok,t122925_ok,t122926_ok,t122927_ok]
  decide +kernel
def t84252 : CertTree := (.branch false t122920 [(1,t122921),(5,t122922),(8,t122923)])
theorem t84252_ok : checkTreeNode 11 72 10 [1,0,5,4,7,0,6,2,0,3] [] [] t84252 = true := by
  dsimp only [t84252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122920_ok,t122921_ok,t122922_ok,t122923_ok]
  decide +kernel
def t84251 : CertTree := (.advance 8 10 t122919)
theorem t84251_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,0,2,7,3] [] [] t84251 = true := by
  dsimp only [t84251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122919_ok]
  decide +kernel
def t84250 : CertTree := (.advance 7 9 t122918)
theorem t84250_ok : checkTreeNode 11 72 10 [1,5,0,4,0,0,7,2,8,3] [] [] t84250 = true := by
  dsimp only [t84250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122918_ok]
  decide +kernel
def t84249 : CertTree := (.branch false t122914 [(2,t122915),(4,t122916),(8,t122917)])
theorem t84249_ok : checkTreeNode 11 72 10 [1,5,0,4,0,8,7,2,0,3] [] [] t84249 = true := by
  dsimp only [t84249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122914_ok,t122915_ok,t122916_ok,t122917_ok]
  decide +kernel
def t84248 : CertTree := (.branch false t122910 [(2,t122911),(5,t122912),(8,t122913)])
theorem t84248_ok : checkTreeNode 11 72 10 [1,5,0,4,8,0,7,2,0,3] [] [] t84248 = true := by
  dsimp only [t84248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122910_ok,t122911_ok,t122912_ok,t122913_ok]
  decide +kernel
def t84247 : CertTree := (.branch false t122906 [(4,t122907),(5,t122908),(8,t122909)])
theorem t84247_ok : checkTreeNode 11 72 10 [1,5,8,4,0,0,7,2,0,3] [] [] t84247 = true := by
  dsimp only [t84247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122906_ok,t122907_ok,t122908_ok,t122909_ok]
  decide +kernel
def t84246 : CertTree := (.conflictDup 6 8 8 10)
theorem t84246_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,9,2,8,3] [] [] t84246 = true := by
  decide +kernel
def t84245 : CertTree := (.conflictDup 3 5 7 10)
theorem t84245_ok : checkTreeNode 11 72 10 [1,5,0,4,9,7,0,2,8,3] [] [] t84245 = true := by
  decide +kernel
def t84244 : CertTree := (.conflictDup 2 4 7 10)
theorem t84244_ok : checkTreeNode 11 72 10 [1,5,9,4,0,7,0,2,8,3] [] [] t84244 = true := by
  decide +kernel
def t84243 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t84243_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,0,2,8,3] [9] [] t84243 = true := by
  decide +kernel
def t84242 : CertTree := (.advance 6 8 t122905)
theorem t84242_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,8,2,9,3] [] [] t84242 = true := by
  dsimp only [t84242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122905_ok]
  decide +kernel
def t84241 : CertTree := (.advance 6 8 t122904)
theorem t84241_ok : checkTreeNode 11 72 10 [1,5,0,4,9,7,8,2,0,3] [] [] t84241 = true := by
  dsimp only [t84241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122904_ok]
  decide +kernel
def t84240 : CertTree := (.conflictDup 0 3 5 7)
theorem t84240_ok : checkTreeNode 11 72 10 [1,5,9,4,0,7,8,2,0,3] [] [] t84240 = true := by
  decide +kernel
def t84239 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t84239_ok : checkTreeNode 11 72 10 [1,5,0,4,0,7,8,2,0,3] [9] [] t84239 = true := by
  decide +kernel
def t84238 : CertTree := (.conflictDup 3 5 8 10)
theorem t84238_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,0,2,9,3] [] [] t84238 = true := by
  decide +kernel
def t84237 : CertTree := (.branch false t122901 [(2,t122902),(8,t122903)])
theorem t84237_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,9,2,0,3] [] [] t84237 = true := by
  dsimp only [t84237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122901_ok,t122902_ok,t122903_ok]
  decide +kernel
def t84236 : CertTree := (.conflictDup 0 3 4 6)
theorem t84236_ok : checkTreeNode 11 72 10 [1,5,9,4,8,7,0,2,0,3] [] [] t84236 = true := by
  decide +kernel
def t84235 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84235_ok : checkTreeNode 11 72 10 [1,5,0,4,8,7,0,2,0,3] [9] [] t84235 = true := by
  decide +kernel
def t84234 : CertTree := (.conflictDup 3 5 7 9)
theorem t84234_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,8,2,9,3] [] [] t84234 = true := by
  decide +kernel
def t84233 : CertTree := (.advance 6 8 t122900)
theorem t84233_ok : checkTreeNode 11 72 10 [1,5,0,4,7,9,8,2,0,3] [] [] t84233 = true := by
  dsimp only [t84233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122900_ok]
  decide +kernel
def t84232 : CertTree := (.dual 16 [(1,p 0x54a4a0524e4483143188),(2,p 0x2a5250252722318a),(1,p 0x318c)] [])
theorem t84232_ok : checkTreeNode 11 72 10 [1,5,9,4,7,0,8,2,0,3] [] [] t84232 = true := by
  decide +kernel
def t84231 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t84231_ok : checkTreeNode 11 72 10 [1,5,0,4,7,0,8,2,0,3] [9] [] t84231 = true := by
  decide +kernel
def t84230 : CertTree := (.conflictDup 3 5 7 9)
theorem t84230_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,0,2,9,3] [] [] t84230 = true := by
  decide +kernel
def t84229 : CertTree := (.conflictDup 3 5 6 8)
theorem t84229_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,9,2,0,3] [] [] t84229 = true := by
  decide +kernel
def t84228 : CertTree := (.conflictDup 0 3 4 6)
theorem t84228_ok : checkTreeNode 11 72 10 [1,5,9,4,7,8,0,2,0,3] [] [] t84228 = true := by
  decide +kernel
def t84227 : CertTree := (.dual 4 [(1,p 0x1529282241cc24318818c2)] [])
theorem t84227_ok : checkTreeNode 11 72 10 [1,5,0,4,7,8,0,2,0,3] [9] [] t84227 = true := by
  decide +kernel
def t50249 : CertTree := (.branch false t84271 [(2,t84272),(6,t84273),(8,t84274)])
theorem t50249_ok : checkTreeNode 11 72 9 [1,7,0,4,6,5,0,2,0,3] [] [] t50249 = true := by
  dsimp only [t50249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84271_ok,t84272_ok,t84273_ok,t84274_ok]
  decide +kernel
def t50248 : CertTree := (.conflictDup 2 4 7 9)
theorem t50248_ok : checkTreeNode 11 72 9 [1,0,6,4,0,5,7,2,8,3] [] [] t50248 = true := by
  decide +kernel
def t50247 : CertTree := (.conflictDup 3 5 5 7)
theorem t50247_ok : checkTreeNode 11 72 9 [1,0,6,4,8,5,7,2,0,3] [] [] t50247 = true := by
  decide +kernel
def t50246 : CertTree := (.conflictDup 0 2 6 8)
theorem t50246_ok : checkTreeNode 11 72 9 [1,8,6,4,0,5,7,2,0,3] [] [] t50246 = true := by
  decide +kernel
def t50245 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t50245_ok : checkTreeNode 11 72 9 [1,0,6,4,0,5,7,2,0,3] [8] [] t50245 = true := by
  decide +kernel
def t50244 : CertTree := (.conflictDup 3 5 8 10)
theorem t50244_ok : checkTreeNode 11 72 9 [1,0,6,4,7,5,0,2,8,3] [] [] t50244 = true := by
  decide +kernel
def t50243 : CertTree := (.conflictDup 2 4 6 8)
theorem t50243_ok : checkTreeNode 11 72 9 [1,0,6,4,7,5,8,2,0,3] [] [] t50243 = true := by
  decide +kernel
def t50242 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t50242_ok : checkTreeNode 11 72 9 [1,8,6,4,7,5,0,2,0,3] [] [] t50242 = true := by
  decide +kernel
def t50241 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50241_ok : checkTreeNode 11 72 9 [1,0,6,4,7,5,0,2,0,3] [8] [] t50241 = true := by
  decide +kernel
def t50240 : CertTree := (.branch false t84267 [(2,t84268),(4,t84269),(6,t84270)])
theorem t50240_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,0,2,8,3] [] [] t50240 = true := by
  dsimp only [t50240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84267_ok,t84268_ok,t84269_ok,t84270_ok]
  decide +kernel
def t50239 : CertTree := (.branch false t84263 [(2,t84264),(4,t84265),(8,t84266)])
theorem t50239_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,8,2,0,3] [] [] t50239 = true := by
  dsimp only [t50239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84263_ok,t84264_ok,t84265_ok,t84266_ok]
  decide +kernel
def t50238 : CertTree := (.branch false t84259 [(2,t84260),(6,t84261),(8,t84262)])
theorem t50238_ok : checkTreeNode 11 72 9 [1,6,0,4,8,5,0,2,0,3] [] [] t50238 = true := by
  dsimp only [t50238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84259_ok,t84260_ok,t84261_ok,t84262_ok]
  decide +kernel
def t50237 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t50237_ok : checkTreeNode 11 72 9 [1,6,8,4,0,5,0,2,0,3] [] [] t50237 = true := by
  decide +kernel
def t50236 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t50236_ok : checkTreeNode 11 72 9 [1,6,0,4,0,5,0,2,0,3] [8] [] t50236 = true := by
  decide +kernel
def t50235 : CertTree := (.advance 3 5 t84258)
theorem t50235_ok : checkTreeNode 11 72 9 [1,0,7,4,5,0,6,2,0,3] [] [] t50235 = true := by
  dsimp only [t50235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84258_ok]
  decide +kernel
def t50234 : CertTree := (.advance 3 5 t84257)
theorem t50234_ok : checkTreeNode 11 72 9 [1,7,0,4,5,6,0,2,0,3] [] [] t50234 = true := by
  dsimp only [t50234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84257_ok]
  decide +kernel
def t50233 : CertTree := (.conflictDup 2 4 7 9)
theorem t50233_ok : checkTreeNode 11 72 9 [1,0,6,4,5,7,0,2,8,3] [] [] t50233 = true := by
  decide +kernel
def t50232 : CertTree := (.conflictDup 2 4 6 8)
theorem t50232_ok : checkTreeNode 11 72 9 [1,0,6,4,5,7,8,2,0,3] [] [] t50232 = true := by
  decide +kernel
def t50231 : CertTree := (.conflictDup 0 2 3 5)
theorem t50231_ok : checkTreeNode 11 72 9 [1,8,6,4,5,7,0,2,0,3] [] [] t50231 = true := by
  decide +kernel
def t50230 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50230_ok : checkTreeNode 11 72 9 [1,0,6,4,5,7,0,2,0,3] [8] [] t50230 = true := by
  decide +kernel
def t50229 : CertTree := (.advance 3 5 t84256)
theorem t50229_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,0,2,8,3] [] [] t50229 = true := by
  dsimp only [t50229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84256_ok]
  decide +kernel
def t50228 : CertTree := (.advance 3 5 t84255)
theorem t50228_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,8,2,0,3] [] [] t50228 = true := by
  dsimp only [t50228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84255_ok]
  decide +kernel
def t50227 : CertTree := (.advance 3 5 t84254)
theorem t50227_ok : checkTreeNode 11 72 9 [1,6,0,4,5,8,0,2,0,3] [] [] t50227 = true := by
  dsimp only [t50227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84254_ok]
  decide +kernel
def t50226 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50226_ok : checkTreeNode 11 72 9 [1,6,8,4,5,0,0,2,0,3] [] [] t50226 = true := by
  decide +kernel
def t50225 : CertTree := (.dual 10003 [(1429,p 0xa94941544731431882c418820c2),(1428,p 0x94a4318c)] [])
theorem t50225_ok : checkTreeNode 11 72 9 [1,6,0,4,5,0,0,2,0,3] [8] [] t50225 = true := by
  decide +kernel
def t50224 : CertTree := (.advance 2 4 t84253)
theorem t50224_ok : checkTreeNode 11 72 9 [1,0,5,4,0,7,6,2,0,3] [] [] t50224 = true := by
  dsimp only [t50224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84253_ok]
  decide +kernel
def t50223 : CertTree := (.advance 2 4 t84252)
theorem t50223_ok : checkTreeNode 11 72 9 [1,0,5,4,7,0,6,2,0,3] [] [] t50223 = true := by
  dsimp only [t50223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84252_ok]
  decide +kernel
def t50222 : CertTree := (.conflictDup 3 5 8 10)
theorem t50222_ok : checkTreeNode 11 72 9 [1,0,5,4,7,6,0,2,8,3] [] [] t50222 = true := by
  decide +kernel
def t50221 : CertTree := (.conflictDup 2 5 5 8)
theorem t50221_ok : checkTreeNode 11 72 9 [1,0,5,4,7,6,8,2,0,3] [] [] t50221 = true := by
  decide +kernel
def t50220 : CertTree := (.conflictDup 1 3 4 6)
theorem t50220_ok : checkTreeNode 11 72 9 [1,8,5,4,7,6,0,2,0,3] [] [] t50220 = true := by
  decide +kernel
def t50219 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50219_ok : checkTreeNode 11 72 9 [1,0,5,4,7,6,0,2,0,3] [8] [] t50219 = true := by
  decide +kernel
def t50218 : CertTree := (.conflictDup 4 6 7 10)
theorem t50218_ok : checkTreeNode 11 72 9 [1,0,5,4,6,7,0,2,8,3] [] [] t50218 = true := by
  decide +kernel
def t50217 : CertTree := (.conflictDup 3 5 6 8)
theorem t50217_ok : checkTreeNode 11 72 9 [1,0,5,4,6,7,8,2,0,3] [] [] t50217 = true := by
  decide +kernel
def t50216 : CertTree := (.conflictDup 1 3 4 6)
theorem t50216_ok : checkTreeNode 11 72 9 [1,8,5,4,6,7,0,2,0,3] [] [] t50216 = true := by
  decide +kernel
def t50215 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t50215_ok : checkTreeNode 11 72 9 [1,0,5,4,6,7,0,2,0,3] [8] [] t50215 = true := by
  decide +kernel
def t50214 : CertTree := (.conflictDup 6 8 8 10)
theorem t50214_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,8,2,7,3] [] [] t50214 = true := by
  decide +kernel
def t50213 : CertTree := (.advance 7 9 t84251)
theorem t50213_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,0,2,7,3] [] [] t50213 = true := by
  dsimp only [t50213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84251_ok]
  decide +kernel
def t50212 : CertTree := (.conflictDup 3 5 7 10)
theorem t50212_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,0,2,7,3] [] [] t50212 = true := by
  decide +kernel
def t50211 : CertTree := (.conflictDup 2 4 7 10)
theorem t50211_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,0,2,7,3] [] [] t50211 = true := by
  decide +kernel
def t50210 : CertTree := (.dual 10004 [(78,p 0x2aaa6494834618828c2),(310,p 0x2a99e31482c418820c2),(620,p 0x2a99a31482c418820c2),(310,p 0x2a89a31482c418820c2),(232,p 0x3cd34629020c6),(698,p 0x6962948)] [])
theorem t50210_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,0,2,7,3] [8] [] t50210 = true := by
  decide +kernel
def t50209 : CertTree := (.advance 6 8 t84250)
theorem t50209_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,7,2,8,3] [] [] t50209 = true := by
  dsimp only [t50209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84250_ok]
  decide +kernel
def t50208 : CertTree := (.advance 6 8 t84249)
theorem t50208_ok : checkTreeNode 11 72 9 [1,5,0,4,0,8,7,2,0,3] [] [] t50208 = true := by
  dsimp only [t50208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84249_ok]
  decide +kernel
def t50207 : CertTree := (.advance 6 8 t84248)
theorem t50207_ok : checkTreeNode 11 72 9 [1,5,0,4,8,0,7,2,0,3] [] [] t50207 = true := by
  dsimp only [t50207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84248_ok]
  decide +kernel
def t50206 : CertTree := (.advance 6 8 t84247)
theorem t50206_ok : checkTreeNode 11 72 9 [1,5,8,4,0,0,7,2,0,3] [] [] t50206 = true := by
  dsimp only [t50206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84247_ok]
  decide +kernel
def t50205 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t50205_ok : checkTreeNode 11 72 9 [1,5,0,4,0,0,7,2,0,3] [8] [] t50205 = true := by
  decide +kernel
def t50204 : CertTree := (.branch false t84243 [(2,t84244),(4,t84245),(6,t84246)])
theorem t50204_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,0,2,8,3] [] [] t50204 = true := by
  dsimp only [t50204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84243_ok,t84244_ok,t84245_ok,t84246_ok]
  decide +kernel
def t50203 : CertTree := (.branch false t84239 [(2,t84240),(4,t84241),(8,t84242)])
theorem t50203_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,8,2,0,3] [] [] t50203 = true := by
  dsimp only [t50203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84239_ok,t84240_ok,t84241_ok,t84242_ok]
  decide +kernel
def t50202 : CertTree := (.branch false t84235 [(2,t84236),(6,t84237),(8,t84238)])
theorem t50202_ok : checkTreeNode 11 72 9 [1,5,0,4,8,7,0,2,0,3] [] [] t50202 = true := by
  dsimp only [t50202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84235_ok,t84236_ok,t84237_ok,t84238_ok]
  decide +kernel
def t50201 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462902946),(1,p 0xa94941120e61a2948)] [])
theorem t50201_ok : checkTreeNode 11 72 9 [1,5,8,4,0,7,0,2,0,3] [] [] t50201 = true := by
  decide +kernel
def t50200 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t50200_ok : checkTreeNode 11 72 9 [1,5,0,4,0,7,0,2,0,3] [8] [] t50200 = true := by
  decide +kernel
def t50199 : CertTree := (.conflictDup 3 5 8 10)
theorem t50199_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,0,2,8,3] [] [] t50199 = true := by
  decide +kernel
def t50198 : CertTree := (.branch false t84231 [(2,t84232),(5,t84233),(8,t84234)])
theorem t50198_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,8,2,0,3] [] [] t50198 = true := by
  dsimp only [t50198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84231_ok,t84232_ok,t84233_ok,t84234_ok]
  decide +kernel
def t50197 : CertTree := (.branch false t84227 [(2,t84228),(6,t84229),(8,t84230)])
theorem t50197_ok : checkTreeNode 11 72 9 [1,5,0,4,7,8,0,2,0,3] [] [] t50197 = true := by
  dsimp only [t50197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t84227_ok,t84228_ok,t84229_ok,t84230_ok]
  decide +kernel
def t50196 : CertTree := (.dual 10000 [(833,p 0xa9494154473143188),(834,p 0xa9494114463143188),(416,p 0x54a4a089a318a)] [])
theorem t50196_ok : checkTreeNode 11 72 9 [1,5,8,4,7,0,0,2,0,3] [] [] t50196 = true := by
  decide +kernel
def t50195 : CertTree := (.dual 10003 [(1429,p 0xa94941544731431882c418820c2),(1428,p 0x94a4318c)] [])
theorem t50195_ok : checkTreeNode 11 72 9 [1,5,0,4,7,0,0,2,0,3] [8] [] t50195 = true := by
  decide +kernel
def t25730 : CertTree := (.conflictDup 6 8 8 10)
theorem t25730_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,7,2,6,3] [] [] t25730 = true := by
  decide +kernel
def t25729 : CertTree := (.conflictDup 3 5 7 10)
theorem t25729_ok : checkTreeNode 11 72 8 [1,0,0,4,7,5,0,2,6,3] [] [] t25729 = true := by
  decide +kernel
def t25728 : CertTree := (.conflictDup 2 4 7 10)
theorem t25728_ok : checkTreeNode 11 72 8 [1,0,7,4,0,5,0,2,6,3] [] [] t25728 = true := by
  decide +kernel
def t25727 : CertTree := (.conflictDup 0 2 7 9)
theorem t25727_ok : checkTreeNode 11 72 8 [1,7,0,4,0,5,0,2,6,3] [] [] t25727 = true := by
  decide +kernel
def t25726 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t25726_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,0,2,6,3] [7] [] t25726 = true := by
  decide +kernel
def t25725 : CertTree := (.dual 30 [(1,p 0x4472906962882),(2,p 0x3c62905922082),(2,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t25725_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,6,2,7,3] [] [] t25725 = true := by
  decide +kernel
def t25724 : CertTree := (.conflictDup 3 5 5 7)
theorem t25724_ok : checkTreeNode 11 72 8 [1,0,0,4,7,5,6,2,0,3] [] [] t25724 = true := by
  decide +kernel
def t25723 : CertTree := (.conflictDup 2 4 5 7)
theorem t25723_ok : checkTreeNode 11 72 8 [1,0,7,4,0,5,6,2,0,3] [] [] t25723 = true := by
  decide +kernel
def t25722 : CertTree := (.conflictDup 0 2 6 8)
theorem t25722_ok : checkTreeNode 11 72 8 [1,7,0,4,0,5,6,2,0,3] [] [] t25722 = true := by
  decide +kernel
def t25721 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t25721_ok : checkTreeNode 11 72 8 [1,0,0,4,0,5,6,2,0,3] [7] [] t25721 = true := by
  decide +kernel
def t25720 : CertTree := (.conflictDup 3 5 8 10)
theorem t25720_ok : checkTreeNode 11 72 8 [1,0,0,4,6,5,0,2,7,3] [] [] t25720 = true := by
  decide +kernel
def t25719 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t25719_ok : checkTreeNode 11 72 8 [1,0,0,4,6,5,7,2,0,3] [] [] t25719 = true := by
  decide +kernel
def t25718 : CertTree := (.conflictDup 2 4 4 6)
theorem t25718_ok : checkTreeNode 11 72 8 [1,0,7,4,6,5,0,2,0,3] [] [] t25718 = true := by
  decide +kernel
def t25717 : CertTree := (.advance 0 2 t50249)
theorem t25717_ok : checkTreeNode 11 72 8 [1,7,0,4,6,5,0,2,0,3] [] [] t25717 = true := by
  dsimp only [t25717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50249_ok]
  decide +kernel
def t25716 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25716_ok : checkTreeNode 11 72 8 [1,0,0,4,6,5,0,2,0,3] [7] [] t25716 = true := by
  decide +kernel
def t25715 : CertTree := (.conflictDup 2 4 8 10)
theorem t25715_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,0,2,7,3] [] [] t25715 = true := by
  decide +kernel
def t25714 : CertTree := (.branch false t50245 [(1,t50246),(4,t50247),(8,t50248)])
theorem t25714_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,7,2,0,3] [] [] t25714 = true := by
  dsimp only [t25714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50245_ok,t50246_ok,t50247_ok,t50248_ok]
  decide +kernel
def t25713 : CertTree := (.branch false t50241 [(1,t50242),(6,t50243),(8,t50244)])
theorem t25713_ok : checkTreeNode 11 72 8 [1,0,6,4,7,5,0,2,0,3] [] [] t25713 = true := by
  dsimp only [t25713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50241_ok,t50242_ok,t50243_ok,t50244_ok]
  decide +kernel
def t25712 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25712_ok : checkTreeNode 11 72 8 [1,7,6,4,0,5,0,2,0,3] [] [] t25712 = true := by
  decide +kernel
def t25711 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25711_ok : checkTreeNode 11 72 8 [1,0,6,4,0,5,0,2,0,3] [7] [] t25711 = true := by
  decide +kernel
def t25710 : CertTree := (.branch false t50236 [(2,t50237),(4,t50238),(6,t50239),(8,t50240)])
theorem t25710_ok : checkTreeNode 11 72 8 [1,6,0,4,0,5,0,2,0,3] [] [] t25710 = true := by
  dsimp only [t25710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50236_ok,t50237_ok,t50238_ok,t50239_ok,t50240_ok]
  decide +kernel
def t25709 : CertTree := (.conflictDup 3 5 7 9)
theorem t25709_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,6,2,7,3] [] [] t25709 = true := by
  decide +kernel
def t25708 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t25708_ok : checkTreeNode 11 72 8 [1,0,0,4,5,7,6,2,0,3] [] [] t25708 = true := by
  decide +kernel
def t25707 : CertTree := (.advance 6 8 t50235)
theorem t25707_ok : checkTreeNode 11 72 8 [1,0,7,4,5,0,6,2,0,3] [] [] t25707 = true := by
  dsimp only [t25707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50235_ok]
  decide +kernel
def t25706 : CertTree := (.conflictDup 0 2 6 8)
theorem t25706_ok : checkTreeNode 11 72 8 [1,7,0,4,5,0,6,2,0,3] [] [] t25706 = true := by
  decide +kernel
def t25705 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t25705_ok : checkTreeNode 11 72 8 [1,0,0,4,5,0,6,2,0,3] [7] [] t25705 = true := by
  decide +kernel
def t25704 : CertTree := (.conflictDup 3 5 7 9)
theorem t25704_ok : checkTreeNode 11 72 8 [1,0,0,4,5,6,0,2,7,3] [] [] t25704 = true := by
  decide +kernel
def t25703 : CertTree := (.conflictDup 3 5 6 8)
theorem t25703_ok : checkTreeNode 11 72 8 [1,0,0,4,5,6,7,2,0,3] [] [] t25703 = true := by
  decide +kernel
def t25702 : CertTree := (.conflictDup 2 4 4 6)
theorem t25702_ok : checkTreeNode 11 72 8 [1,0,7,4,5,6,0,2,0,3] [] [] t25702 = true := by
  decide +kernel
def t25701 : CertTree := (.advance 0 2 t50234)
theorem t25701_ok : checkTreeNode 11 72 8 [1,7,0,4,5,6,0,2,0,3] [] [] t25701 = true := by
  dsimp only [t25701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50234_ok]
  decide +kernel
def t25700 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t25700_ok : checkTreeNode 11 72 8 [1,0,0,4,5,6,0,2,0,3] [7] [] t25700 = true := by
  decide +kernel
def t25699 : CertTree := (.conflictDup 2 4 8 10)
theorem t25699_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,0,2,7,3] [] [] t25699 = true := by
  decide +kernel
def t25698 : CertTree := (.conflictDup 3 5 6 8)
theorem t25698_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,7,2,0,3] [] [] t25698 = true := by
  decide +kernel
def t25697 : CertTree := (.branch false t50230 [(1,t50231),(6,t50232),(8,t50233)])
theorem t25697_ok : checkTreeNode 11 72 8 [1,0,6,4,5,7,0,2,0,3] [] [] t25697 = true := by
  dsimp only [t25697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50230_ok,t50231_ok,t50232_ok,t50233_ok]
  decide +kernel
def t25696 : CertTree := (.dual 5 [(1,p 0xa9494134463143188)] [])
theorem t25696_ok : checkTreeNode 11 72 8 [1,7,6,4,5,0,0,2,0,3] [] [] t25696 = true := by
  decide +kernel
def t25695 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25695_ok : checkTreeNode 11 72 8 [1,0,6,4,5,0,0,2,0,3] [7] [] t25695 = true := by
  decide +kernel
def t25694 : CertTree := (.branch false t50225 [(2,t50226),(5,t50227),(6,t50228),(8,t50229)])
theorem t25694_ok : checkTreeNode 11 72 8 [1,6,0,4,5,0,0,2,0,3] [] [] t25694 = true := by
  dsimp only [t25694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50225_ok,t50226_ok,t50227_ok,t50228_ok,t50229_ok]
  decide +kernel
def t25693 : CertTree := (.conflictDup 2 4 7 9)
theorem t25693_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,6,2,7,3] [] [] t25693 = true := by
  decide +kernel
def t25692 : CertTree := (.advance 6 8 t50224)
theorem t25692_ok : checkTreeNode 11 72 8 [1,0,5,4,0,7,6,2,0,3] [] [] t25692 = true := by
  dsimp only [t25692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50224_ok]
  decide +kernel
def t25691 : CertTree := (.advance 6 8 t50223)
theorem t25691_ok : checkTreeNode 11 72 8 [1,0,5,4,7,0,6,2,0,3] [] [] t25691 = true := by
  dsimp only [t25691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50223_ok]
  decide +kernel
def t25690 : CertTree := (.conflictDup 0 2 6 8)
theorem t25690_ok : checkTreeNode 11 72 8 [1,7,5,4,0,0,6,2,0,3] [] [] t25690 = true := by
  decide +kernel
def t25689 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t25689_ok : checkTreeNode 11 72 8 [1,0,5,4,0,0,6,2,0,3] [7] [] t25689 = true := by
  decide +kernel
def t25688 : CertTree := (.conflictDup 2 4 7 9)
theorem t25688_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,0,2,7,3] [] [] t25688 = true := by
  decide +kernel
def t25687 : CertTree := (.conflictDup 2 4 6 8)
theorem t25687_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,7,2,0,3] [] [] t25687 = true := by
  decide +kernel
def t25686 : CertTree := (.branch false t50219 [(1,t50220),(6,t50221),(8,t50222)])
theorem t25686_ok : checkTreeNode 11 72 8 [1,0,5,4,7,6,0,2,0,3] [] [] t25686 = true := by
  dsimp only [t25686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50219_ok,t50220_ok,t50221_ok,t50222_ok]
  decide +kernel
def t25685 : CertTree := (.dual 5 [(1,p 0x1529282641cc3462902946)] [])
theorem t25685_ok : checkTreeNode 11 72 8 [1,7,5,4,0,6,0,2,0,3] [] [] t25685 = true := by
  decide +kernel
def t25684 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t25684_ok : checkTreeNode 11 72 8 [1,0,5,4,0,6,0,2,0,3] [7] [] t25684 = true := by
  decide +kernel
def t25683 : CertTree := (.conflictDup 3 5 8 10)
theorem t25683_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,0,2,7,3] [] [] t25683 = true := by
  decide +kernel
def t25682 : CertTree := (.conflictDup 2 4 6 8)
theorem t25682_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,7,2,0,3] [] [] t25682 = true := by
  decide +kernel
def t25681 : CertTree := (.branch false t50215 [(1,t50216),(6,t50217),(8,t50218)])
theorem t25681_ok : checkTreeNode 11 72 8 [1,0,5,4,6,7,0,2,0,3] [] [] t25681 = true := by
  dsimp only [t25681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50215_ok,t50216_ok,t50217_ok,t50218_ok]
  decide +kernel
def t25680 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t25680_ok : checkTreeNode 11 72 8 [1,7,5,4,6,0,0,2,0,3] [] [] t25680 = true := by
  decide +kernel
def t25679 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t25679_ok : checkTreeNode 11 72 8 [1,0,5,4,6,0,0,2,0,3] [7] [] t25679 = true := by
  decide +kernel
def t25678 : CertTree := (.branch false t50210 [(2,t50211),(4,t50212),(5,t50213),(6,t50214)])
theorem t25678_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,0,2,7,3] [] [] t25678 = true := by
  dsimp only [t25678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50210_ok,t50211_ok,t50212_ok,t50213_ok,t50214_ok]
  decide +kernel
def t25677 : CertTree := (.branch false t50205 [(2,t50206),(4,t50207),(5,t50208),(8,t50209)])
theorem t25677_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,7,2,0,3] [] [] t25677 = true := by
  dsimp only [t25677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50205_ok,t50206_ok,t50207_ok,t50208_ok,t50209_ok]
  decide +kernel
def t25676 : CertTree := (.branch false t50200 [(2,t50201),(4,t50202),(6,t50203),(8,t50204)])
theorem t25676_ok : checkTreeNode 11 72 8 [1,5,0,4,0,7,0,2,0,3] [] [] t25676 = true := by
  dsimp only [t25676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50200_ok,t50201_ok,t50202_ok,t50203_ok,t50204_ok]
  decide +kernel
def t25675 : CertTree := (.branch false t50195 [(2,t50196),(5,t50197),(6,t50198),(8,t50199)])
theorem t25675_ok : checkTreeNode 11 72 8 [1,5,0,4,7,0,0,2,0,3] [] [] t25675 = true := by
  dsimp only [t25675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50195_ok,t50196_ok,t50197_ok,t50198_ok,t50199_ok]
  decide +kernel
def t25674 : CertTree := (.dual 5 [(1,p 0x2a52504d13462902946)] [])
theorem t25674_ok : checkTreeNode 11 72 8 [1,5,7,4,0,0,0,2,0,3] [] [] t25674 = true := by
  decide +kernel
def t25673 : CertTree := (.dual 7 [(1,p 0x1529282a89e31482c418820c2)] [])
theorem t25673_ok : checkTreeNode 11 72 8 [1,5,0,4,0,0,0,2,0,3] [7] [] t25673 = true := by
  decide +kernel
def t10429 : CertTree := (.branch false t25726 [(1,t25727),(2,t25728),(4,t25729),(6,t25730)])
theorem t10429_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,0,2,6,3] [] [] t10429 = true := by
  dsimp only [t10429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25726_ok,t25727_ok,t25728_ok,t25729_ok,t25730_ok]
  decide +kernel
def t10428 : CertTree := (.branch false t25721 [(1,t25722),(2,t25723),(4,t25724),(8,t25725)])
theorem t10428_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,6,2,0,3] [] [] t10428 = true := by
  dsimp only [t10428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25721_ok,t25722_ok,t25723_ok,t25724_ok,t25725_ok]
  decide +kernel
def t10427 : CertTree := (.branch false t25716 [(1,t25717),(2,t25718),(6,t25719),(8,t25720)])
theorem t10427_ok : checkTreeNode 11 72 7 [1,0,0,4,6,5,0,2,0,3] [] [] t10427 = true := by
  dsimp only [t10427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25716_ok,t25717_ok,t25718_ok,t25719_ok,t25720_ok]
  decide +kernel
def t10426 : CertTree := (.branch false t25711 [(1,t25712),(4,t25713),(6,t25714),(8,t25715)])
theorem t10426_ok : checkTreeNode 11 72 7 [1,0,6,4,0,5,0,2,0,3] [] [] t10426 = true := by
  dsimp only [t10426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25711_ok,t25712_ok,t25713_ok,t25714_ok,t25715_ok]
  decide +kernel
def t10425 : CertTree := (.advance 0 2 t25710)
theorem t10425_ok : checkTreeNode 11 72 7 [1,6,0,4,0,5,0,2,0,3] [] [] t10425 = true := by
  dsimp only [t10425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25710_ok]
  decide +kernel
def t10424 : CertTree := (.dual 50 [(2,p 0x1529282a51cc4472906962882),(4,p 0x1529282a41cc3c62905922082),(1,p 0x2a525034629048a1082)] [])
theorem t10424_ok : checkTreeNode 11 72 7 [1,0,0,4,0,5,0,2,0,3] [6] [] t10424 = true := by
  decide +kernel
def t10423 : CertTree := (.conflictDup 3 5 8 10)
theorem t10423_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,0,2,6,3] [] [] t10423 = true := by
  decide +kernel
def t10422 : CertTree := (.branch false t25705 [(1,t25706),(2,t25707),(5,t25708),(8,t25709)])
theorem t10422_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,6,2,0,3] [] [] t10422 = true := by
  dsimp only [t10422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25705_ok,t25706_ok,t25707_ok,t25708_ok,t25709_ok]
  decide +kernel
def t10421 : CertTree := (.branch false t25700 [(1,t25701),(2,t25702),(6,t25703),(8,t25704)])
theorem t10421_ok : checkTreeNode 11 72 7 [1,0,0,4,5,6,0,2,0,3] [] [] t10421 = true := by
  dsimp only [t10421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25700_ok,t25701_ok,t25702_ok,t25703_ok,t25704_ok]
  decide +kernel
def t10420 : CertTree := (.branch false t25695 [(1,t25696),(5,t25697),(6,t25698),(8,t25699)])
theorem t10420_ok : checkTreeNode 11 72 7 [1,0,6,4,5,0,0,2,0,3] [] [] t10420 = true := by
  dsimp only [t10420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25695_ok,t25696_ok,t25697_ok,t25698_ok,t25699_ok]
  decide +kernel
def t10419 : CertTree := (.advance 0 2 t25694)
theorem t10419_ok : checkTreeNode 11 72 7 [1,6,0,4,5,0,0,2,0,3] [] [] t10419 = true := by
  dsimp only [t10419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25694_ok]
  decide +kernel
def t10418 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t10418_ok : checkTreeNode 11 72 7 [1,0,0,4,5,0,0,2,0,3] [6] [] t10418 = true := by
  decide +kernel
def t10417 : CertTree := (.conflictDup 2 4 8 10)
theorem t10417_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,0,2,6,3] [] [] t10417 = true := by
  decide +kernel
def t10416 : CertTree := (.branch false t25689 [(1,t25690),(4,t25691),(5,t25692),(8,t25693)])
theorem t10416_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,6,2,0,3] [] [] t10416 = true := by
  dsimp only [t10416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25689_ok,t25690_ok,t25691_ok,t25692_ok,t25693_ok]
  decide +kernel
def t10415 : CertTree := (.branch false t25684 [(1,t25685),(4,t25686),(6,t25687),(8,t25688)])
theorem t10415_ok : checkTreeNode 11 72 7 [1,0,5,4,0,6,0,2,0,3] [] [] t10415 = true := by
  dsimp only [t10415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25684_ok,t25685_ok,t25686_ok,t25687_ok,t25688_ok]
  decide +kernel
def t10414 : CertTree := (.branch false t25679 [(1,t25680),(5,t25681),(6,t25682),(8,t25683)])
theorem t10414_ok : checkTreeNode 11 72 7 [1,0,5,4,6,0,0,2,0,3] [] [] t10414 = true := by
  dsimp only [t10414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25679_ok,t25680_ok,t25681_ok,t25682_ok,t25683_ok]
  decide +kernel
def t10413 : CertTree := (.dual 4 [(1,p 0x2a52504513452902946)] [])
theorem t10413_ok : checkTreeNode 11 72 7 [1,6,5,4,0,0,0,2,0,3] [] [] t10413 = true := by
  decide +kernel
def t10412 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394818a3162882),(2,p 0x1529282a89e314814a3122082),(2,p 0xa94940f3cd14a40e1882),(1,p 0x52523cd14a50a1082)] [])
theorem t10412_ok : checkTreeNode 11 72 7 [1,0,5,4,0,0,0,2,0,3] [6] [] t10412 = true := by
  decide +kernel
def t10411 : CertTree := (.branch false t25673 [(2,t25674),(4,t25675),(5,t25676),(6,t25677),(8,t25678)])
theorem t10411_ok : checkTreeNode 11 72 7 [1,5,0,4,0,0,0,2,0,3] [] [] t10411 = true := by
  dsimp only [t10411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25673_ok,t25674_ok,t25675_ok,t25676_ok,t25677_ok,t25678_ok]
  decide +kernel
def t3273 : CertTree := (.branch false t10424 [(1,t10425),(2,t10426),(4,t10427),(6,t10428),(8,t10429)])
theorem t3273_ok : checkTreeNode 11 72 6 [1,0,0,4,0,5,0,2,0,3] [] [] t3273 = true := by
  dsimp only [t3273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10424_ok,t10425_ok,t10426_ok,t10427_ok,t10428_ok,t10429_ok]
  decide +kernel
def t3272 : CertTree := (.branch false t10418 [(1,t10419),(2,t10420),(5,t10421),(6,t10422),(8,t10423)])
theorem t3272_ok : checkTreeNode 11 72 6 [1,0,0,4,5,0,0,2,0,3] [] [] t3272 = true := by
  dsimp only [t3272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10418_ok,t10419_ok,t10420_ok,t10421_ok,t10422_ok,t10423_ok]
  decide +kernel
def t3271 : CertTree := (.branch false t10412 [(1,t10413),(4,t10414),(5,t10415),(6,t10416),(8,t10417)])
theorem t3271_ok : checkTreeNode 11 72 6 [1,0,5,4,0,0,0,2,0,3] [] [] t3271 = true := by
  dsimp only [t3271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10412_ok,t10413_ok,t10414_ok,t10415_ok,t10416_ok,t10417_ok]
  decide +kernel
def t3270 : CertTree := (.advance 0 2 t10411)
theorem t3270_ok : checkTreeNode 11 72 6 [1,5,0,4,0,0,0,2,0,3] [] [] t3270 = true := by
  dsimp only [t3270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10411_ok]
  decide +kernel
end Pure11L72
