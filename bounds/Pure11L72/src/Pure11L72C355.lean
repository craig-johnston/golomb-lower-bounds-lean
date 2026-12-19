import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225561 : CertTree := (.conflictDup 2 4 7 10)
theorem t225561_ok : checkTreeNode 11 72 15 [3,9,13,7,1,10,5,14,2,4] [] [] t225561 = true := by
  decide +kernel
def t225560 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t225560_ok : checkTreeNode 11 72 15 [3,9,13,7,1,10,5,0,2,4] [14] [] t225560 = true := by
  decide +kernel
def t225559 : CertTree := (.conflictDup 1 3 7 10)
theorem t225559_ok : checkTreeNode 11 72 15 [3,5,14,11,1,9,7,13,2,4] [] [] t225559 = true := by
  decide +kernel
def t225558 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225558_ok : checkTreeNode 11 72 15 [3,5,0,11,1,9,7,13,2,4] [14] [] t225558 = true := by
  decide +kernel
def t219788 : CertTree := (.conflictDup 5 7 7 9)
theorem t219788_ok : checkTreeNode 11 72 14 [3,9,0,7,1,10,5,13,2,4] [] [] t219788 = true := by
  decide +kernel
def t219787 : CertTree := (.branch false t225560 [(7,t225561)])
theorem t219787_ok : checkTreeNode 11 72 14 [3,9,13,7,1,10,5,0,2,4] [] [] t219787 = true := by
  dsimp only [t219787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225560_ok,t225561_ok]
  decide +kernel
def t219786 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219786_ok : checkTreeNode 11 72 14 [3,9,0,7,1,10,5,0,2,4] [13] [] t219786 = true := by
  decide +kernel
def t219785 : CertTree := (.conflictDup 3 6 6 9)
theorem t219785_ok : checkTreeNode 11 72 14 [3,7,0,8,1,11,5,13,2,4] [] [] t219785 = true := by
  decide +kernel
def t219784 : CertTree := (.conflictDup 1 3 3 6)
theorem t219784_ok : checkTreeNode 11 72 14 [3,7,13,8,1,11,5,0,2,4] [] [] t219784 = true := by
  decide +kernel
def t219783 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219783_ok : checkTreeNode 11 72 14 [3,7,0,8,1,11,5,0,2,4] [13] [] t219783 = true := by
  decide +kernel
def t219782 : CertTree := (.conflictDup 5 7 7 10)
theorem t219782_ok : checkTreeNode 11 72 14 [3,7,5,0,1,8,11,13,2,4] [] [] t219782 = true := by
  decide +kernel
def t219781 : CertTree := (.conflictDup 2 5 5 7)
theorem t219781_ok : checkTreeNode 11 72 14 [3,7,5,13,1,8,11,0,2,4] [] [] t219781 = true := by
  decide +kernel
def t219780 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t219780_ok : checkTreeNode 11 72 14 [3,7,5,0,1,8,11,0,2,4] [13] [] t219780 = true := by
  decide +kernel
def t219779 : CertTree := (.branch false t225558 [(2,t225559)])
theorem t219779_ok : checkTreeNode 11 72 14 [3,5,0,11,1,9,7,13,2,4] [] [] t219779 = true := by
  dsimp only [t219779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225558_ok,t225559_ok]
  decide +kernel
def t219778 : CertTree := (.conflictDup 0 3 3 6)
theorem t219778_ok : checkTreeNode 11 72 14 [3,5,13,11,1,9,7,0,2,4] [] [] t219778 = true := by
  decide +kernel
def t219777 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219777_ok : checkTreeNode 11 72 14 [3,5,0,11,1,9,7,0,2,4] [13] [] t219777 = true := by
  decide +kernel
def t219776 : CertTree := (.conflictDup 4 7 7 10)
theorem t219776_ok : checkTreeNode 11 72 14 [3,5,0,9,1,11,7,13,2,4] [] [] t219776 = true := by
  decide +kernel
def t219775 : CertTree := (.conflictDup 1 3 5 7)
theorem t219775_ok : checkTreeNode 11 72 14 [3,5,13,9,1,11,7,0,2,4] [] [] t219775 = true := by
  decide +kernel
def t219774 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a34518828c2)] [])
theorem t219774_ok : checkTreeNode 11 72 14 [3,5,0,9,1,11,7,0,2,4] [13] [] t219774 = true := by
  decide +kernel
def t219773 : CertTree := (.conflictDup 5 7 7 10)
theorem t219773_ok : checkTreeNode 11 72 14 [3,5,7,0,1,10,9,13,2,4] [] [] t219773 = true := by
  decide +kernel
def t219772 : CertTree := (.conflictDup 2 4 4 7)
theorem t219772_ok : checkTreeNode 11 72 14 [3,5,7,13,1,10,9,0,2,4] [] [] t219772 = true := by
  decide +kernel
def t219771 : CertTree := (.dual 10001 [(1429,p 0x152507162906),(1428,p 0x2508162106)] [])
theorem t219771_ok : checkTreeNode 11 72 14 [3,5,7,0,1,10,9,0,2,4] [13] [] t219771 = true := by
  decide +kernel
def t219770 : CertTree := (.conflictDup 0 3 7 9)
theorem t219770_ok : checkTreeNode 11 72 14 [3,5,7,0,1,9,11,13,2,4] [] [] t219770 = true := by
  decide +kernel
def t219769 : CertTree := (.conflictDup 2 4 5 7)
theorem t219769_ok : checkTreeNode 11 72 14 [3,5,7,13,1,9,11,0,2,4] [] [] t219769 = true := by
  decide +kernel
def t219768 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t219768_ok : checkTreeNode 11 72 14 [3,5,7,0,1,9,11,0,2,4] [13] [] t219768 = true := by
  decide +kernel
def t206779 : CertTree := (.conflictDup 3 6 6 10)
theorem t206779_ok : checkTreeNode 11 72 13 [3,10,0,7,1,12,5,9,2,4] [] [] t206779 = true := by
  decide +kernel
def t206778 : CertTree := (.conflictDup 2 5 6 10)
theorem t206778_ok : checkTreeNode 11 72 13 [3,10,12,7,1,0,5,9,2,4] [] [] t206778 = true := by
  decide +kernel
def t206777 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206777_ok : checkTreeNode 11 72 13 [3,10,0,7,1,0,5,9,2,4] [12] [] t206777 = true := by
  decide +kernel
def t206776 : CertTree := (.branch false t219786 [(2,t219787),(7,t219788)])
theorem t206776_ok : checkTreeNode 11 72 13 [3,9,0,7,1,10,5,0,2,4] [] [] t206776 = true := by
  dsimp only [t206776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219786_ok,t219787_ok,t219788_ok]
  decide +kernel
def t206775 : CertTree := (.conflictDup 0 3 7 10)
theorem t206775_ok : checkTreeNode 11 72 13 [3,8,7,9,1,0,5,12,2,4] [] [] t206775 = true := by
  decide +kernel
def t206774 : CertTree := (.conflictDup 2 5 5 7)
theorem t206774_ok : checkTreeNode 11 72 13 [3,8,7,9,1,12,5,0,2,4] [] [] t206774 = true := by
  decide +kernel
def t206773 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206773_ok : checkTreeNode 11 72 13 [3,8,7,9,1,0,5,0,2,4] [12] [] t206773 = true := by
  decide +kernel
def t206772 : CertTree := (.conflictDup 1 3 7 10)
theorem t206772_ok : checkTreeNode 11 72 13 [3,7,11,0,1,8,5,12,2,4] [] [] t206772 = true := by
  decide +kernel
def t206771 : CertTree := (.conflictDup 3 5 5 7)
theorem t206771_ok : checkTreeNode 11 72 13 [3,7,11,12,1,8,5,0,2,4] [] [] t206771 = true := by
  decide +kernel
def t206770 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206770_ok : checkTreeNode 11 72 13 [3,7,11,0,1,8,5,0,2,4] [12] [] t206770 = true := by
  decide +kernel
def t206769 : CertTree := (.conflictDup 5 7 7 10)
theorem t206769_ok : checkTreeNode 11 72 13 [3,7,0,8,1,12,5,11,2,4] [] [] t206769 = true := by
  decide +kernel
def t206768 : CertTree := (.conflictDup 0 3 6 10)
theorem t206768_ok : checkTreeNode 11 72 13 [3,7,12,8,1,0,5,11,2,4] [] [] t206768 = true := by
  decide +kernel
def t206767 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206767_ok : checkTreeNode 11 72 13 [3,7,0,8,1,0,5,11,2,4] [12] [] t206767 = true := by
  decide +kernel
def t206766 : CertTree := (.branch false t219783 [(2,t219784),(7,t219785)])
theorem t206766_ok : checkTreeNode 11 72 13 [3,7,0,8,1,11,5,0,2,4] [] [] t206766 = true := by
  dsimp only [t206766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219783_ok,t219784_ok,t219785_ok]
  decide +kernel
def t206765 : CertTree := (.conflictDup 1 3 7 10)
theorem t206765_ok : checkTreeNode 11 72 13 [3,7,11,8,1,0,5,12,2,4] [] [] t206765 = true := by
  decide +kernel
def t206764 : CertTree := (.conflictDup 1 3 4 7)
theorem t206764_ok : checkTreeNode 11 72 13 [3,7,11,8,1,12,5,0,2,4] [] [] t206764 = true := by
  decide +kernel
def t206763 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206763_ok : checkTreeNode 11 72 13 [3,7,11,8,1,0,5,0,2,4] [12] [] t206763 = true := by
  decide +kernel
def t206762 : CertTree := (.conflictDup 2 6 6 10)
theorem t206762_ok : checkTreeNode 11 72 13 [3,0,5,12,1,7,10,9,2,4] [] [] t206762 = true := by
  decide +kernel
def t206761 : CertTree := (.conflictDup 0 2 7 10)
theorem t206761_ok : checkTreeNode 11 72 13 [3,12,5,0,1,7,10,9,2,4] [] [] t206761 = true := by
  decide +kernel
def t206760 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t206760_ok : checkTreeNode 11 72 13 [3,0,5,0,1,7,10,9,2,4] [12] [] t206760 = true := by
  decide +kernel
def t206759 : CertTree := (.branch false t219780 [(3,t219781),(7,t219782)])
theorem t206759_ok : checkTreeNode 11 72 13 [3,7,5,0,1,8,11,0,2,4] [] [] t206759 = true := by
  dsimp only [t206759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219780_ok,t219781_ok,t219782_ok]
  decide +kernel
def t206758 : CertTree := (.branch false t219777 [(2,t219778),(7,t219779)])
theorem t206758_ok : checkTreeNode 11 72 13 [3,5,0,11,1,9,7,0,2,4] [] [] t206758 = true := by
  dsimp only [t206758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219777_ok,t219778_ok,t219779_ok]
  decide +kernel
def t206757 : CertTree := (.conflictDup 4 6 7 9)
theorem t206757_ok : checkTreeNode 11 72 13 [3,5,0,9,1,12,7,11,2,4] [] [] t206757 = true := by
  decide +kernel
def t206756 : CertTree := (.conflictDup 1 3 7 10)
theorem t206756_ok : checkTreeNode 11 72 13 [3,5,12,9,1,0,7,11,2,4] [] [] t206756 = true := by
  decide +kernel
def t206755 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t206755_ok : checkTreeNode 11 72 13 [3,5,0,9,1,0,7,11,2,4] [12] [] t206755 = true := by
  decide +kernel
def t206754 : CertTree := (.branch false t219774 [(2,t219775),(7,t219776)])
theorem t206754_ok : checkTreeNode 11 72 13 [3,5,0,9,1,11,7,0,2,4] [] [] t206754 = true := by
  dsimp only [t206754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219774_ok,t219775_ok,t219776_ok]
  decide +kernel
def t206753 : CertTree := (.conflictDup 1 4 6 10)
theorem t206753_ok : checkTreeNode 11 72 13 [3,5,11,9,1,0,7,12,2,4] [] [] t206753 = true := by
  decide +kernel
def t206752 : CertTree := (.conflictDup 0 3 5 7)
theorem t206752_ok : checkTreeNode 11 72 13 [3,5,11,9,1,12,7,0,2,4] [] [] t206752 = true := by
  decide +kernel
def t206751 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206751_ok : checkTreeNode 11 72 13 [3,5,11,9,1,0,7,0,2,4] [12] [] t206751 = true := by
  decide +kernel
def t206750 : CertTree := (.conflictDup 1 3 7 9)
theorem t206750_ok : checkTreeNode 11 72 13 [3,5,9,10,1,0,7,12,2,4] [] [] t206750 = true := by
  decide +kernel
def t206749 : CertTree := (.conflictDup 2 4 5 7)
theorem t206749_ok : checkTreeNode 11 72 13 [3,5,9,10,1,12,7,0,2,4] [] [] t206749 = true := by
  decide +kernel
def t206748 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t206748_ok : checkTreeNode 11 72 13 [3,5,9,10,1,0,7,0,2,4] [12] [] t206748 = true := by
  decide +kernel
def t206747 : CertTree := (.branch false t219771 [(3,t219772),(7,t219773)])
theorem t206747_ok : checkTreeNode 11 72 13 [3,5,7,0,1,10,9,0,2,4] [] [] t206747 = true := by
  dsimp only [t206747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219771_ok,t219772_ok,t219773_ok]
  decide +kernel
def t206746 : CertTree := (.branch false t219768 [(3,t219769),(7,t219770)])
theorem t206746_ok : checkTreeNode 11 72 13 [3,5,7,0,1,9,11,0,2,4] [] [] t206746 = true := by
  dsimp only [t206746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219768_ok,t219769_ok,t219770_ok]
  decide +kernel
def t182152 : CertTree := (.branch false t206777 [(2,t206778),(5,t206779)])
theorem t182152_ok : checkTreeNode 11 72 12 [3,10,0,7,1,0,5,9,2,4] [] [] t182152 = true := by
  dsimp only [t182152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206777_ok,t206778_ok,t206779_ok]
  decide +kernel
def t182151 : CertTree := (.conflictDup 2 5 7 10)
theorem t182151_ok : checkTreeNode 11 72 12 [3,10,9,7,1,0,5,11,2,4] [] [] t182151 = true := by
  decide +kernel
def t182150 : CertTree := (.conflictDup 2 4 5 7)
theorem t182150_ok : checkTreeNode 11 72 12 [3,10,9,7,1,11,5,0,2,4] [] [] t182150 = true := by
  decide +kernel
def t182149 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182149_ok : checkTreeNode 11 72 12 [3,10,9,7,1,0,5,0,2,4] [11] [] t182149 = true := by
  decide +kernel
def t182148 : CertTree := (.advance 0 2 t206776)
theorem t182148_ok : checkTreeNode 11 72 12 [3,9,0,7,1,10,5,0,2,4] [] [] t182148 = true := by
  dsimp only [t182148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206776_ok]
  decide +kernel
def t182147 : CertTree := (.conflictDup 2 4 7 10)
theorem t182147_ok : checkTreeNode 11 72 12 [3,9,10,7,1,0,5,11,2,4] [] [] t182147 = true := by
  decide +kernel
def t182146 : CertTree := (.conflictDup 2 4 4 7)
theorem t182146_ok : checkTreeNode 11 72 12 [3,9,10,7,1,11,5,0,2,4] [] [] t182146 = true := by
  decide +kernel
def t182145 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182145_ok : checkTreeNode 11 72 12 [3,9,10,7,1,0,5,0,2,4] [11] [] t182145 = true := by
  decide +kernel
def t182144 : CertTree := (.conflictDup 1 3 7 10)
theorem t182144_ok : checkTreeNode 11 72 12 [3,10,7,8,1,0,5,11,2,4] [] [] t182144 = true := by
  decide +kernel
def t182143 : CertTree := (.conflictDup 2 5 5 7)
theorem t182143_ok : checkTreeNode 11 72 12 [3,10,7,8,1,11,5,0,2,4] [] [] t182143 = true := by
  decide +kernel
def t182142 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t182142_ok : checkTreeNode 11 72 12 [3,10,7,8,1,0,5,0,2,4] [11] [] t182142 = true := by
  decide +kernel
def t182141 : CertTree := (.branch false t206773 [(5,t206774),(7,t206775)])
theorem t182141_ok : checkTreeNode 11 72 12 [3,8,7,9,1,0,5,0,2,4] [] [] t182141 = true := by
  dsimp only [t182141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206773_ok,t206774_ok,t206775_ok]
  decide +kernel
def t182140 : CertTree := (.conflictDup 5 7 7 9)
theorem t182140_ok : checkTreeNode 11 72 12 [3,7,0,0,1,8,5,11,2,4] [] [] t182140 = true := by
  decide +kernel
def t182139 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t182139_ok : checkTreeNode 11 72 12 [3,7,0,11,1,8,5,0,2,4] [] [] t182139 = true := by
  decide +kernel
def t182138 : CertTree := (.branch false t206770 [(3,t206771),(7,t206772)])
theorem t182138_ok : checkTreeNode 11 72 12 [3,7,11,0,1,8,5,0,2,4] [] [] t182138 = true := by
  dsimp only [t182138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206770_ok,t206771_ok,t206772_ok]
  decide +kernel
def t182137 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t182137_ok : checkTreeNode 11 72 12 [3,7,0,0,1,8,5,0,2,4] [11] [] t182137 = true := by
  decide +kernel
def t182136 : CertTree := (.branch false t206767 [(2,t206768),(5,t206769)])
theorem t182136_ok : checkTreeNode 11 72 12 [3,7,0,8,1,0,5,11,2,4] [] [] t182136 = true := by
  dsimp only [t182136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206767_ok,t206768_ok,t206769_ok]
  decide +kernel
def t182135 : CertTree := (.advance 4 6 t206766)
theorem t182135_ok : checkTreeNode 11 72 12 [3,7,0,8,1,11,5,0,2,4] [] [] t182135 = true := by
  dsimp only [t182135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206766_ok]
  decide +kernel
def t182134 : CertTree := (.branch false t206763 [(5,t206764),(7,t206765)])
theorem t182134_ok : checkTreeNode 11 72 12 [3,7,11,8,1,0,5,0,2,4] [] [] t182134 = true := by
  dsimp only [t182134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206763_ok,t206764_ok,t206765_ok]
  decide +kernel
def t182133 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182133_ok : checkTreeNode 11 72 12 [3,7,0,8,1,0,5,0,2,4] [11] [] t182133 = true := by
  decide +kernel
def t182132 : CertTree := (.conflictDup 4 6 7 9)
theorem t182132_ok : checkTreeNode 11 72 12 [3,0,5,8,1,11,7,10,2,4] [] [] t182132 = true := by
  decide +kernel
def t182131 : CertTree := (.conflictDup 1 3 7 10)
theorem t182131_ok : checkTreeNode 11 72 12 [3,11,5,8,1,0,7,10,2,4] [] [] t182131 = true := by
  decide +kernel
def t182130 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t182130_ok : checkTreeNode 11 72 12 [3,0,5,8,1,0,7,10,2,4] [11] [] t182130 = true := by
  decide +kernel
def t182129 : CertTree := (.branch false t206760 [(1,t206761),(3,t206762)])
theorem t182129_ok : checkTreeNode 11 72 12 [3,0,5,0,1,7,10,9,2,4] [] [] t182129 = true := by
  dsimp only [t182129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206760_ok,t206761_ok,t206762_ok]
  decide +kernel
def t182128 : CertTree := (.conflictDup 4 7 7 10)
theorem t182128_ok : checkTreeNode 11 72 12 [3,10,5,0,1,7,9,11,2,4] [] [] t182128 = true := by
  decide +kernel
def t182127 : CertTree := (.conflictDup 2 4 5 7)
theorem t182127_ok : checkTreeNode 11 72 12 [3,10,5,11,1,7,9,0,2,4] [] [] t182127 = true := by
  decide +kernel
def t182126 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t182126_ok : checkTreeNode 11 72 12 [3,10,5,0,1,7,9,0,2,4] [11] [] t182126 = true := by
  decide +kernel
def t182125 : CertTree := (.dual 2 [(1,p 0x739c2908),(1,p 0x39ce)] [])
theorem t182125_ok : checkTreeNode 11 72 12 [3,7,5,0,1,8,0,11,2,4] [] [] t182125 = true := by
  decide +kernel
def t182124 : CertTree := (.advance 1 3 t206759)
theorem t182124_ok : checkTreeNode 11 72 12 [3,7,5,0,1,8,11,0,2,4] [] [] t182124 = true := by
  dsimp only [t182124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206759_ok]
  decide +kernel
def t182123 : CertTree := (.conflictDup 1 3 3 5)
theorem t182123_ok : checkTreeNode 11 72 12 [3,7,5,11,1,8,0,0,2,4] [] [] t182123 = true := by
  decide +kernel
def t182122 : CertTree := (.dual 10000 [(667,p 0x2aa90730839468a41852082902),(666,p 0x154c739839ca2c520c2904),(1334,p 0x2239ce)] [])
theorem t182122_ok : checkTreeNode 11 72 12 [3,7,5,0,1,8,0,0,2,4] [11] [] t182122 = true := by
  decide +kernel
def t182121 : CertTree := (.conflictDup 4 7 7 10)
theorem t182121_ok : checkTreeNode 11 72 12 [3,5,0,0,1,9,7,11,2,4] [] [] t182121 = true := by
  decide +kernel
def t182120 : CertTree := (.advance 3 5 t206758)
theorem t182120_ok : checkTreeNode 11 72 12 [3,5,0,11,1,9,7,0,2,4] [] [] t182120 = true := by
  dsimp only [t182120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206758_ok]
  decide +kernel
def t182119 : CertTree := (.conflictDup 1 3 5 7)
theorem t182119_ok : checkTreeNode 11 72 12 [3,5,11,0,1,9,7,0,2,4] [] [] t182119 = true := by
  decide +kernel
def t182118 : CertTree := (.dual 5 [(1,p 0xa90838d1c318818c2),(1,p 0x842058e18c4)] [])
theorem t182118_ok : checkTreeNode 11 72 12 [3,5,0,0,1,9,7,0,2,4] [11] [] t182118 = true := by
  decide +kernel
def t182117 : CertTree := (.branch false t206755 [(2,t206756),(5,t206757)])
theorem t182117_ok : checkTreeNode 11 72 12 [3,5,0,9,1,0,7,11,2,4] [] [] t182117 = true := by
  dsimp only [t182117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206755_ok,t206756_ok,t206757_ok]
  decide +kernel
def t182116 : CertTree := (.advance 4 6 t206754)
theorem t182116_ok : checkTreeNode 11 72 12 [3,5,0,9,1,11,7,0,2,4] [] [] t182116 = true := by
  dsimp only [t182116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206754_ok]
  decide +kernel
def t182115 : CertTree := (.branch false t206751 [(5,t206752),(7,t206753)])
theorem t182115_ok : checkTreeNode 11 72 12 [3,5,11,9,1,0,7,0,2,4] [] [] t182115 = true := by
  dsimp only [t182115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206751_ok,t206752_ok,t206753_ok]
  decide +kernel
def t182114 : CertTree := (.dual 10000 [(1111,p 0x2a520e44831439882c518828c2),(556,p 0x21081a318a)] [])
theorem t182114_ok : checkTreeNode 11 72 12 [3,5,0,9,1,0,7,0,2,4] [11] [] t182114 = true := by
  decide +kernel
def t182113 : CertTree := (.branch false t206748 [(5,t206749),(7,t206750)])
theorem t182113_ok : checkTreeNode 11 72 12 [3,5,9,10,1,0,7,0,2,4] [] [] t182113 = true := by
  dsimp only [t182113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206748_ok,t206749_ok,t206750_ok]
  decide +kernel
def t182112 : CertTree := (.advance 1 3 t206747)
theorem t182112_ok : checkTreeNode 11 72 12 [3,5,7,0,1,10,9,0,2,4] [] [] t182112 = true := by
  dsimp only [t182112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206747_ok]
  decide +kernel
def t182111 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t182111_ok : checkTreeNode 11 72 12 [3,5,7,0,1,9,0,11,2,4] [] [] t182111 = true := by
  decide +kernel
def t182110 : CertTree := (.advance 1 3 t206746)
theorem t182110_ok : checkTreeNode 11 72 12 [3,5,7,0,1,9,11,0,2,4] [] [] t182110 = true := by
  dsimp only [t182110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206746_ok]
  decide +kernel
def t182109 : CertTree := (.conflictDup 1 3 3 5)
theorem t182109_ok : checkTreeNode 11 72 12 [3,5,7,11,1,9,0,0,2,4] [] [] t182109 = true := by
  decide +kernel
def t182108 : CertTree := (.dual 10000 [(667,p 0x2aa90730839468a41852082902),(666,p 0x154c739839ca2c520c2904),(1334,p 0x2239ce)] [])
theorem t182108_ok : checkTreeNode 11 72 12 [3,5,7,0,1,9,0,0,2,4] [11] [] t182108 = true := by
  decide +kernel
def t149008 : CertTree := (.conflictDup 5 7 7 9)
theorem t149008_ok : checkTreeNode 11 72 11 [3,0,9,0,1,7,5,10,2,4] [] [] t149008 = true := by
  decide +kernel
def t149007 : CertTree := (.dual 9998 [(789,p 0x54a41c520c29051a3082),(527,p 0x21080e1882)] [])
theorem t149007_ok : checkTreeNode 11 72 11 [3,0,9,10,1,7,5,0,2,4] [] [] t149007 = true := by
  decide +kernel
def t149006 : CertTree := (.conflictDup 0 2 4 7)
theorem t149006_ok : checkTreeNode 11 72 11 [3,10,9,0,1,7,5,0,2,4] [] [] t149006 = true := by
  decide +kernel
def t149005 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t149005_ok : checkTreeNode 11 72 11 [3,0,9,0,1,7,5,0,2,4] [10] [] t149005 = true := by
  decide +kernel
def t149004 : CertTree := (.conflictDup 5 7 7 10)
theorem t149004_ok : checkTreeNode 11 72 11 [3,0,0,7,1,10,5,9,2,4] [] [] t149004 = true := by
  decide +kernel
def t149003 : CertTree := (.dual 2 [(1,p 0xd18c50a1082)] [])
theorem t149003_ok : checkTreeNode 11 72 11 [3,0,10,7,1,0,5,9,2,4] [] [] t149003 = true := by
  decide +kernel
def t149002 : CertTree := (.advance 7 9 t182152)
theorem t149002_ok : checkTreeNode 11 72 11 [3,10,0,7,1,0,5,9,2,4] [] [] t149002 = true := by
  dsimp only [t149002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182152_ok]
  decide +kernel
def t149001 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t149001_ok : checkTreeNode 11 72 11 [3,0,0,7,1,0,5,9,2,4] [10] [] t149001 = true := by
  decide +kernel
def t149000 : CertTree := (.conflictDup 2 4 7 10)
theorem t149000_ok : checkTreeNode 11 72 11 [3,0,9,7,1,0,5,10,2,4] [] [] t149000 = true := by
  decide +kernel
def t148999 : CertTree := (.conflictDup 2 4 4 7)
theorem t148999_ok : checkTreeNode 11 72 11 [3,0,9,7,1,10,5,0,2,4] [] [] t148999 = true := by
  decide +kernel
def t148998 : CertTree := (.branch false t182149 [(5,t182150),(7,t182151)])
theorem t148998_ok : checkTreeNode 11 72 11 [3,10,9,7,1,0,5,0,2,4] [] [] t148998 = true := by
  dsimp only [t148998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182149_ok,t182150_ok,t182151_ok]
  decide +kernel
def t148997 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148997_ok : checkTreeNode 11 72 11 [3,0,9,7,1,0,5,0,2,4] [10] [] t148997 = true := by
  decide +kernel
def t148996 : CertTree := (.conflictDup 0 2 7 9)
theorem t148996_ok : checkTreeNode 11 72 11 [3,9,0,7,1,0,5,10,2,4] [] [] t148996 = true := by
  decide +kernel
def t148995 : CertTree := (.advance 4 6 t182148)
theorem t148995_ok : checkTreeNode 11 72 11 [3,9,0,7,1,10,5,0,2,4] [] [] t148995 = true := by
  dsimp only [t148995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182148_ok]
  decide +kernel
def t148994 : CertTree := (.branch false t182145 [(5,t182146),(7,t182147)])
theorem t148994_ok : checkTreeNode 11 72 11 [3,9,10,7,1,0,5,0,2,4] [] [] t148994 = true := by
  dsimp only [t148994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182145_ok,t182146_ok,t182147_ok]
  decide +kernel
def t148993 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t148993_ok : checkTreeNode 11 72 11 [3,9,0,7,1,0,5,0,2,4] [10] [] t148993 = true := by
  decide +kernel
def t148992 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148992_ok : checkTreeNode 11 72 11 [3,0,7,0,1,8,5,10,2,4] [] [] t148992 = true := by
  decide +kernel
def t148991 : CertTree := (.dual 9998 [(789,p 0x54a41c520c29051a3082),(527,p 0x21080e1882)] [])
theorem t148991_ok : checkTreeNode 11 72 11 [3,0,7,10,1,8,5,0,2,4] [] [] t148991 = true := by
  decide +kernel
def t148990 : CertTree := (.conflictDup 0 2 5 7)
theorem t148990_ok : checkTreeNode 11 72 11 [3,10,7,0,1,8,5,0,2,4] [] [] t148990 = true := by
  decide +kernel
def t148989 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148989_ok : checkTreeNode 11 72 11 [3,0,7,0,1,8,5,0,2,4] [10] [] t148989 = true := by
  decide +kernel
def t148988 : CertTree := (.conflictDup 2 5 7 10)
theorem t148988_ok : checkTreeNode 11 72 11 [3,0,7,8,1,0,5,10,2,4] [] [] t148988 = true := by
  decide +kernel
def t148987 : CertTree := (.conflictDup 2 4 5 7)
theorem t148987_ok : checkTreeNode 11 72 11 [3,0,7,8,1,10,5,0,2,4] [] [] t148987 = true := by
  decide +kernel
def t148986 : CertTree := (.branch false t182142 [(5,t182143),(7,t182144)])
theorem t148986_ok : checkTreeNode 11 72 11 [3,10,7,8,1,0,5,0,2,4] [] [] t148986 = true := by
  dsimp only [t148986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182142_ok,t182143_ok,t182144_ok]
  decide +kernel
def t148985 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148985_ok : checkTreeNode 11 72 11 [3,0,7,8,1,0,5,0,2,4] [10] [] t148985 = true := by
  decide +kernel
def t148984 : CertTree := (.advance 0 2 t182141)
theorem t148984_ok : checkTreeNode 11 72 11 [3,8,7,9,1,0,5,0,2,4] [] [] t148984 = true := by
  dsimp only [t148984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182141_ok]
  decide +kernel
def t148983 : CertTree := (.branch false t182137 [(2,t182138),(3,t182139),(7,t182140)])
theorem t148983_ok : checkTreeNode 11 72 11 [3,7,0,0,1,8,5,0,2,4] [] [] t148983 = true := by
  dsimp only [t148983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182137_ok,t182138_ok,t182139_ok,t182140_ok]
  decide +kernel
def t148982 : CertTree := (.branch false t182133 [(2,t182134),(5,t182135),(7,t182136)])
theorem t148982_ok : checkTreeNode 11 72 11 [3,7,0,8,1,0,5,0,2,4] [] [] t148982 = true := by
  dsimp only [t148982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182133_ok,t182134_ok,t182135_ok,t182136_ok]
  decide +kernel
def t148981 : CertTree := (.conflictDup 4 7 7 10)
theorem t148981_ok : checkTreeNode 11 72 11 [3,0,5,0,1,8,7,10,2,4] [] [] t148981 = true := by
  decide +kernel
def t148980 : CertTree := (.conflictDup 2 4 5 7)
theorem t148980_ok : checkTreeNode 11 72 11 [3,0,5,10,1,8,7,0,2,4] [] [] t148980 = true := by
  decide +kernel
def t148979 : CertTree := (.conflictDup 1 3 5 7)
theorem t148979_ok : checkTreeNode 11 72 11 [3,10,5,0,1,8,7,0,2,4] [] [] t148979 = true := by
  decide +kernel
def t148978 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148978_ok : checkTreeNode 11 72 11 [3,0,5,0,1,8,7,0,2,4] [10] [] t148978 = true := by
  decide +kernel
def t148977 : CertTree := (.branch false t182130 [(1,t182131),(5,t182132)])
theorem t148977_ok : checkTreeNode 11 72 11 [3,0,5,8,1,0,7,10,2,4] [] [] t148977 = true := by
  dsimp only [t148977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182130_ok,t182131_ok,t182132_ok]
  decide +kernel
def t148976 : CertTree := (.dual 9998 [(789,p 0x54a41c520c29051a3082),(527,p 0x21080e1882)] [])
theorem t148976_ok : checkTreeNode 11 72 11 [3,0,5,8,1,10,7,0,2,4] [] [] t148976 = true := by
  decide +kernel
def t148975 : CertTree := (.conflictDup 0 2 2 4)
theorem t148975_ok : checkTreeNode 11 72 11 [3,10,5,8,1,0,7,0,2,4] [] [] t148975 = true := by
  decide +kernel
def t148974 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148974_ok : checkTreeNode 11 72 11 [3,0,5,8,1,0,7,0,2,4] [10] [] t148974 = true := by
  decide +kernel
def t148973 : CertTree := (.advance 7 9 t182129)
theorem t148973_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,10,9,2,4] [] [] t148973 = true := by
  dsimp only [t148973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182129_ok]
  decide +kernel
def t148972 : CertTree := (.conflictDup 2 4 7 10)
theorem t148972_ok : checkTreeNode 11 72 11 [3,0,5,10,1,7,0,9,2,4] [] [] t148972 = true := by
  decide +kernel
def t148971 : CertTree := (.conflictDup 1 3 7 10)
theorem t148971_ok : checkTreeNode 11 72 11 [3,10,5,0,1,7,0,9,2,4] [] [] t148971 = true := by
  decide +kernel
def t148970 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148970_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,0,9,2,4] [10] [] t148970 = true := by
  decide +kernel
def t148969 : CertTree := (.conflictDup 5 7 7 10)
theorem t148969_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,9,10,2,4] [] [] t148969 = true := by
  decide +kernel
def t148968 : CertTree := (.conflictDup 2 5 5 7)
theorem t148968_ok : checkTreeNode 11 72 11 [3,0,5,10,1,7,9,0,2,4] [] [] t148968 = true := by
  decide +kernel
def t148967 : CertTree := (.branch false t182126 [(3,t182127),(7,t182128)])
theorem t148967_ok : checkTreeNode 11 72 11 [3,10,5,0,1,7,9,0,2,4] [] [] t148967 = true := by
  dsimp only [t148967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182126_ok,t182127_ok,t182128_ok]
  decide +kernel
def t148966 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148966_ok : checkTreeNode 11 72 11 [3,0,5,0,1,7,9,0,2,4] [10] [] t148966 = true := by
  decide +kernel
def t148965 : CertTree := (.conflictDup 0 2 7 9)
theorem t148965_ok : checkTreeNode 11 72 11 [3,9,5,0,1,7,0,10,2,4] [] [] t148965 = true := by
  decide +kernel
def t148964 : CertTree := (.conflictDup 0 3 5 7)
theorem t148964_ok : checkTreeNode 11 72 11 [3,9,5,0,1,7,10,0,2,4] [] [] t148964 = true := by
  decide +kernel
def t148963 : CertTree := (.dual 16 [(2,p 0x2aa8e730739439c8),(1,p 0x2a39ce),(1,p 0x2239ce)] [])
theorem t148963_ok : checkTreeNode 11 72 11 [3,9,5,10,1,7,0,0,2,4] [] [] t148963 = true := by
  decide +kernel
def t148962 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t148962_ok : checkTreeNode 11 72 11 [3,9,5,0,1,7,0,0,2,4] [10] [] t148962 = true := by
  decide +kernel
def t148961 : CertTree := (.conflictDup 2 4 7 9)
theorem t148961_ok : checkTreeNode 11 72 11 [3,0,5,7,1,0,9,10,2,4] [] [] t148961 = true := by
  decide +kernel
def t148960 : CertTree := (.dual 9997 [(833,p 0x54a41c520c29051a3082),(1667,p 0x1084)] [])
theorem t148960_ok : checkTreeNode 11 72 11 [3,0,5,7,1,10,9,0,2,4] [] [] t148960 = true := by
  decide +kernel
def t148959 : CertTree := (.conflictDup 0 2 2 5)
theorem t148959_ok : checkTreeNode 11 72 11 [3,10,5,7,1,0,9,0,2,4] [] [] t148959 = true := by
  decide +kernel
def t148958 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t148958_ok : checkTreeNode 11 72 11 [3,0,5,7,1,0,9,0,2,4] [10] [] t148958 = true := by
  decide +kernel
def t148957 : CertTree := (.branch false t182122 [(3,t182123),(6,t182124),(7,t182125)])
theorem t148957_ok : checkTreeNode 11 72 11 [3,7,5,0,1,8,0,0,2,4] [] [] t148957 = true := by
  dsimp only [t148957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182122_ok,t182123_ok,t182124_ok,t182125_ok]
  decide +kernel
def t148956 : CertTree := (.conflictDup 4 6 7 9)
theorem t148956_ok : checkTreeNode 11 72 11 [3,5,0,0,1,10,7,9,2,4] [] [] t148956 = true := by
  decide +kernel
def t148955 : CertTree := (.conflictDup 3 5 7 9)
theorem t148955_ok : checkTreeNode 11 72 11 [3,5,0,10,1,0,7,9,2,4] [] [] t148955 = true := by
  decide +kernel
def t148954 : CertTree := (.conflictDup 1 3 7 10)
theorem t148954_ok : checkTreeNode 11 72 11 [3,5,10,0,1,0,7,9,2,4] [] [] t148954 = true := by
  decide +kernel
def t148953 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148953_ok : checkTreeNode 11 72 11 [3,5,0,0,1,0,7,9,2,4] [10] [] t148953 = true := by
  decide +kernel
def t148952 : CertTree := (.branch false t182118 [(2,t182119),(3,t182120),(7,t182121)])
theorem t148952_ok : checkTreeNode 11 72 11 [3,5,0,0,1,9,7,0,2,4] [] [] t148952 = true := by
  dsimp only [t148952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182118_ok,t182119_ok,t182120_ok,t182121_ok]
  decide +kernel
def t148951 : CertTree := (.branch false t182114 [(2,t182115),(5,t182116),(7,t182117)])
theorem t148951_ok : checkTreeNode 11 72 11 [3,5,0,9,1,0,7,0,2,4] [] [] t148951 = true := by
  dsimp only [t148951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182114_ok,t182115_ok,t182116_ok,t182117_ok]
  decide +kernel
def t148950 : CertTree := (.conflictDup 0 3 6 8)
theorem t148950_ok : checkTreeNode 11 72 11 [3,5,9,0,1,0,7,10,2,4] [] [] t148950 = true := by
  decide +kernel
def t148949 : CertTree := (.conflictDup 0 3 5 7)
theorem t148949_ok : checkTreeNode 11 72 11 [3,5,9,0,1,10,7,0,2,4] [] [] t148949 = true := by
  decide +kernel
def t148948 : CertTree := (.advance 3 5 t182113)
theorem t148948_ok : checkTreeNode 11 72 11 [3,5,9,10,1,0,7,0,2,4] [] [] t148948 = true := by
  dsimp only [t148948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182113_ok]
  decide +kernel
def t148947 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t148947_ok : checkTreeNode 11 72 11 [3,5,9,0,1,0,7,0,2,4] [10] [] t148947 = true := by
  decide +kernel
def t148946 : CertTree := (.conflictDup 1 3 7 9)
theorem t148946_ok : checkTreeNode 11 72 11 [3,5,7,0,1,0,9,10,2,4] [] [] t148946 = true := by
  decide +kernel
def t148945 : CertTree := (.advance 4 6 t182112)
theorem t148945_ok : checkTreeNode 11 72 11 [3,5,7,0,1,10,9,0,2,4] [] [] t148945 = true := by
  dsimp only [t148945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182112_ok]
  decide +kernel
def t148944 : CertTree := (.dual 5 [(1,p 0x2a4a0e3c73143188)] [])
theorem t148944_ok : checkTreeNode 11 72 11 [3,5,7,10,1,0,9,0,2,4] [] [] t148944 = true := by
  decide +kernel
def t148943 : CertTree := (.dual 10004 [(556,p 0x2a520e44831478a41852082902),(1111,p 0xa92838f1cc5162906)] [])
theorem t148943_ok : checkTreeNode 11 72 11 [3,5,7,0,1,0,9,0,2,4] [10] [] t148943 = true := by
  decide +kernel
def t148942 : CertTree := (.branch false t182108 [(3,t182109),(6,t182110),(7,t182111)])
theorem t148942_ok : checkTreeNode 11 72 11 [3,5,7,0,1,9,0,0,2,4] [] [] t148942 = true := by
  dsimp only [t148942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182108_ok,t182109_ok,t182110_ok,t182111_ok]
  decide +kernel
def t109798 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t109798_ok : checkTreeNode 11 72 10 [3,0,8,0,1,0,9,5,2,4] [] [] t109798 = true := by
  decide +kernel
def t109797 : CertTree := (.dual 5000 [(294,p 0x1524e612728d14830e1882),(1765,p 0x39ce14840a1082),(294,p 0x739c1084)] [])
theorem t109797_ok : checkTreeNode 11 72 10 [3,0,8,0,1,9,0,5,2,4] [] [] t109797 = true := by
  decide +kernel
def t109796 : CertTree := (.dual 4 [(1,p 0x4cd18c50a1082),(1,p 0x3cd18c50a1082)] [])
theorem t109796_ok : checkTreeNode 11 72 10 [3,0,8,9,1,0,0,5,2,4] [] [] t109796 = true := by
  decide +kernel
def t109795 : CertTree := (.dual 2 [(1,p 0x113463142908)] [])
theorem t109795_ok : checkTreeNode 11 72 10 [3,9,8,0,1,0,0,5,2,4] [] [] t109795 = true := by
  decide +kernel
def t109794 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t109794_ok : checkTreeNode 11 72 10 [3,0,8,0,1,0,0,5,2,4] [9] [] t109794 = true := by
  decide +kernel
def t109793 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t109793_ok : checkTreeNode 11 72 10 [3,0,0,0,1,7,5,9,2,4] [] [] t109793 = true := by
  decide +kernel
def t109792 : CertTree := (.dual 9998 [(769,p 0x2a520e290614828841079a3082),(1154,p 0xa1082)] [])
theorem t109792_ok : checkTreeNode 11 72 10 [3,0,0,9,1,7,5,0,2,4] [] [] t109792 = true := by
  decide +kernel
def t109791 : CertTree := (.branch false t149005 [(1,t149006),(3,t149007),(7,t149008)])
theorem t109791_ok : checkTreeNode 11 72 10 [3,0,9,0,1,7,5,0,2,4] [] [] t109791 = true := by
  dsimp only [t109791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149005_ok,t149006_ok,t149007_ok,t149008_ok]
  decide +kernel
def t109790 : CertTree := (.conflictDup 0 2 5 7)
theorem t109790_ok : checkTreeNode 11 72 10 [3,9,0,0,1,7,5,0,2,4] [] [] t109790 = true := by
  decide +kernel
def t109789 : CertTree := (.dual 30 [(1,p 0x54a41c520c21051e6962882),(2,p 0x2a520e21061a5922082),(2,p 0x29081638e1882),(1,p 0x10840a1082)] [])
theorem t109789_ok : checkTreeNode 11 72 10 [3,0,0,0,1,7,5,0,2,4] [9] [] t109789 = true := by
  decide +kernel
def t109788 : CertTree := (.branch false t149001 [(1,t149002),(2,t149003),(5,t149004)])
theorem t109788_ok : checkTreeNode 11 72 10 [3,0,0,7,1,0,5,9,2,4] [] [] t109788 = true := by
  dsimp only [t109788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149001_ok,t149002_ok,t149003_ok,t149004_ok]
  decide +kernel
def t109787 : CertTree := (.dual 9998 [(769,p 0x2a520e290614828841079a3082),(1154,p 0xa1082)] [])
theorem t109787_ok : checkTreeNode 11 72 10 [3,0,0,7,1,9,5,0,2,4] [] [] t109787 = true := by
  decide +kernel
def t109786 : CertTree := (.branch false t148997 [(1,t148998),(5,t148999),(7,t149000)])
theorem t109786_ok : checkTreeNode 11 72 10 [3,0,9,7,1,0,5,0,2,4] [] [] t109786 = true := by
  dsimp only [t109786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148997_ok,t148998_ok,t148999_ok,t149000_ok]
  decide +kernel
def t109785 : CertTree := (.branch false t148993 [(2,t148994),(5,t148995),(7,t148996)])
theorem t109785_ok : checkTreeNode 11 72 10 [3,9,0,7,1,0,5,0,2,4] [] [] t109785 = true := by
  dsimp only [t109785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148993_ok,t148994_ok,t148995_ok,t148996_ok]
  decide +kernel
def t109784 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t109784_ok : checkTreeNode 11 72 10 [3,0,0,7,1,0,5,0,2,4] [9] [] t109784 = true := by
  decide +kernel
def t109783 : CertTree := (.branch false t148989 [(1,t148990),(3,t148991),(7,t148992)])
theorem t109783_ok : checkTreeNode 11 72 10 [3,0,7,0,1,8,5,0,2,4] [] [] t109783 = true := by
  dsimp only [t109783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148989_ok,t148990_ok,t148991_ok,t148992_ok]
  decide +kernel
def t109782 : CertTree := (.branch false t148985 [(1,t148986),(5,t148987),(7,t148988)])
theorem t109782_ok : checkTreeNode 11 72 10 [3,0,7,8,1,0,5,0,2,4] [] [] t109782 = true := by
  dsimp only [t109782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148985_ok,t148986_ok,t148987_ok,t148988_ok]
  decide +kernel
def t109781 : CertTree := (.conflictDup 1 3 7 10)
theorem t109781_ok : checkTreeNode 11 72 10 [3,8,7,0,1,0,5,9,2,4] [] [] t109781 = true := by
  decide +kernel
def t109780 : CertTree := (.conflictDup 1 3 4 7)
theorem t109780_ok : checkTreeNode 11 72 10 [3,8,7,0,1,9,5,0,2,4] [] [] t109780 = true := by
  decide +kernel
def t109779 : CertTree := (.advance 3 5 t148984)
theorem t109779_ok : checkTreeNode 11 72 10 [3,8,7,9,1,0,5,0,2,4] [] [] t109779 = true := by
  dsimp only [t109779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148984_ok]
  decide +kernel
def t109778 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109778_ok : checkTreeNode 11 72 10 [3,8,7,0,1,0,5,0,2,4] [9] [] t109778 = true := by
  decide +kernel
def t109777 : CertTree := (.advance 0 2 t148983)
theorem t109777_ok : checkTreeNode 11 72 10 [3,7,0,0,1,8,5,0,2,4] [] [] t109777 = true := by
  dsimp only [t109777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148983_ok]
  decide +kernel
def t109776 : CertTree := (.advance 0 2 t148982)
theorem t109776_ok : checkTreeNode 11 72 10 [3,7,0,8,1,0,5,0,2,4] [] [] t109776 = true := by
  dsimp only [t109776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148982_ok]
  decide +kernel
def t109775 : CertTree := (.conflictDup 1 3 7 10)
theorem t109775_ok : checkTreeNode 11 72 10 [3,7,8,0,1,0,5,9,2,4] [] [] t109775 = true := by
  decide +kernel
def t109774 : CertTree := (.conflictDup 1 3 4 7)
theorem t109774_ok : checkTreeNode 11 72 10 [3,7,8,0,1,9,5,0,2,4] [] [] t109774 = true := by
  decide +kernel
def t109773 : CertTree := (.conflictDup 0 2 3 5)
theorem t109773_ok : checkTreeNode 11 72 10 [3,7,8,9,1,0,5,0,2,4] [] [] t109773 = true := by
  decide +kernel
def t109772 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109772_ok : checkTreeNode 11 72 10 [3,7,8,0,1,0,5,0,2,4] [9] [] t109772 = true := by
  decide +kernel
def t109771 : CertTree := (.branch false t148978 [(1,t148979),(3,t148980),(7,t148981)])
theorem t109771_ok : checkTreeNode 11 72 10 [3,0,5,0,1,8,7,0,2,4] [] [] t109771 = true := by
  dsimp only [t109771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148978_ok,t148979_ok,t148980_ok,t148981_ok]
  decide +kernel
def t109770 : CertTree := (.branch false t148974 [(1,t148975),(5,t148976),(7,t148977)])
theorem t109770_ok : checkTreeNode 11 72 10 [3,0,5,8,1,0,7,0,2,4] [] [] t109770 = true := by
  dsimp only [t109770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148974_ok,t148975_ok,t148976_ok,t148977_ok]
  decide +kernel
def t109769 : CertTree := (.conflictDup 0 2 7 9)
theorem t109769_ok : checkTreeNode 11 72 10 [3,8,5,0,1,0,7,9,2,4] [] [] t109769 = true := by
  decide +kernel
def t109768 : CertTree := (.conflictDup 0 3 5 7)
theorem t109768_ok : checkTreeNode 11 72 10 [3,8,5,0,1,9,7,0,2,4] [] [] t109768 = true := by
  decide +kernel
def t109767 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109767_ok : checkTreeNode 11 72 10 [3,8,5,9,1,0,7,0,2,4] [] [] t109767 = true := by
  decide +kernel
def t109766 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109766_ok : checkTreeNode 11 72 10 [3,8,5,0,1,0,7,0,2,4] [9] [] t109766 = true := by
  decide +kernel
def t109765 : CertTree := (.branch false t148970 [(1,t148971),(3,t148972),(6,t148973)])
theorem t109765_ok : checkTreeNode 11 72 10 [3,0,5,0,1,7,0,9,2,4] [] [] t109765 = true := by
  dsimp only [t109765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148970_ok,t148971_ok,t148972_ok,t148973_ok]
  decide +kernel
def t109764 : CertTree := (.branch false t148966 [(1,t148967),(3,t148968),(7,t148969)])
theorem t109764_ok : checkTreeNode 11 72 10 [3,0,5,0,1,7,9,0,2,4] [] [] t109764 = true := by
  dsimp only [t109764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148966_ok,t148967_ok,t148968_ok,t148969_ok]
  decide +kernel
def t109763 : CertTree := (.dual 10005 [(556,p 0x1554a39851ca1ce41a3082),(555,p 0xa9e39cc1ce50e1882),(556,p 0x54f1ce60e1882)] [])
theorem t109763_ok : checkTreeNode 11 72 10 [3,0,5,9,1,7,0,0,2,4] [] [] t109763 = true := by
  decide +kernel
def t109762 : CertTree := (.branch false t148962 [(3,t148963),(6,t148964),(7,t148965)])
theorem t109762_ok : checkTreeNode 11 72 10 [3,9,5,0,1,7,0,0,2,4] [] [] t109762 = true := by
  dsimp only [t109762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148962_ok,t148963_ok,t148964_ok,t148965_ok]
  decide +kernel
def t109761 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109761_ok : checkTreeNode 11 72 10 [3,0,5,0,1,7,0,0,2,4] [9] [] t109761 = true := by
  decide +kernel
def t109760 : CertTree := (.dual 2 [(1,p 0x3cd18c50a1082)] [])
theorem t109760_ok : checkTreeNode 11 72 10 [3,0,5,7,1,0,0,9,2,4] [] [] t109760 = true := by
  decide +kernel
def t109759 : CertTree := (.branch false t148958 [(1,t148959),(5,t148960),(7,t148961)])
theorem t109759_ok : checkTreeNode 11 72 10 [3,0,5,7,1,0,9,0,2,4] [] [] t109759 = true := by
  dsimp only [t109759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148958_ok,t148959_ok,t148960_ok,t148961_ok]
  decide +kernel
def t109758 : CertTree := (.dual 9 [(1,p 0x1554739839ca1ce4162082),(1,p 0x54f1ce60a1082)] [])
theorem t109758_ok : checkTreeNode 11 72 10 [3,0,5,7,1,9,0,0,2,4] [] [] t109758 = true := by
  decide +kernel
def t109757 : CertTree := (.conflictDup 0 2 2 4)
theorem t109757_ok : checkTreeNode 11 72 10 [3,9,5,7,1,0,0,0,2,4] [] [] t109757 = true := by
  decide +kernel
def t109756 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t109756_ok : checkTreeNode 11 72 10 [3,0,5,7,1,0,0,0,2,4] [9] [] t109756 = true := by
  decide +kernel
def t109755 : CertTree := (.conflictDup 0 3 7 10)
theorem t109755_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,8,9,2,4] [] [] t109755 = true := by
  decide +kernel
def t109754 : CertTree := (.conflictDup 0 2 4 6)
theorem t109754_ok : checkTreeNode 11 72 10 [3,7,5,0,1,9,8,0,2,4] [] [] t109754 = true := by
  decide +kernel
def t109753 : CertTree := (.conflictDup 0 2 3 5)
theorem t109753_ok : checkTreeNode 11 72 10 [3,7,5,9,1,0,8,0,2,4] [] [] t109753 = true := by
  decide +kernel
def t109752 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109752_ok : checkTreeNode 11 72 10 [3,7,5,0,1,0,8,0,2,4] [9] [] t109752 = true := by
  decide +kernel
def t109751 : CertTree := (.advance 0 2 t148957)
theorem t109751_ok : checkTreeNode 11 72 10 [3,7,5,0,1,8,0,0,2,4] [] [] t109751 = true := by
  dsimp only [t109751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148957_ok]
  decide +kernel
def t109750 : CertTree := (.branch false t148953 [(2,t148954),(3,t148955),(5,t148956)])
theorem t109750_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,7,9,2,4] [] [] t109750 = true := by
  dsimp only [t109750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148953_ok,t148954_ok,t148955_ok,t148956_ok]
  decide +kernel
def t109749 : CertTree := (.advance 4 6 t148952)
theorem t109749_ok : checkTreeNode 11 72 10 [3,5,0,0,1,9,7,0,2,4] [] [] t109749 = true := by
  dsimp only [t109749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148952_ok]
  decide +kernel
def t109748 : CertTree := (.advance 3 5 t148951)
theorem t109748_ok : checkTreeNode 11 72 10 [3,5,0,9,1,0,7,0,2,4] [] [] t109748 = true := by
  dsimp only [t109748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148951_ok]
  decide +kernel
def t109747 : CertTree := (.branch false t148947 [(3,t148948),(5,t148949),(7,t148950)])
theorem t109747_ok : checkTreeNode 11 72 10 [3,5,9,0,1,0,7,0,2,4] [] [] t109747 = true := by
  dsimp only [t109747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148947_ok,t148948_ok,t148949_ok,t148950_ok]
  decide +kernel
def t109746 : CertTree := (.dual 10000 [(526,p 0x54a41c890628f2c518828c2),(527,p 0x54a41c78e628d2c318818c2),(526,p 0x54941c78e628b2c318818c2)] [])
theorem t109746_ok : checkTreeNode 11 72 10 [3,5,0,0,1,0,7,0,2,4] [9] [] t109746 = true := by
  decide +kernel
def t109745 : CertTree := (.conflictDup 0 3 7 10)
theorem t109745_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,0,9,2,4] [] [] t109745 = true := by
  decide +kernel
def t109744 : CertTree := (.branch false t148943 [(3,t148944),(5,t148945),(7,t148946)])
theorem t109744_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,9,0,2,4] [] [] t109744 = true := by
  dsimp only [t109744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148943_ok,t148944_ok,t148945_ok,t148946_ok]
  decide +kernel
def t109743 : CertTree := (.advance 4 6 t148942)
theorem t109743_ok : checkTreeNode 11 72 10 [3,5,7,0,1,9,0,0,2,4] [] [] t109743 = true := by
  dsimp only [t109743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148942_ok]
  decide +kernel
def t109742 : CertTree := (.dual 11 [(1,p 0xaaa78e62873103186),(1,p 0x5533c63143188)] [])
theorem t109742_ok : checkTreeNode 11 72 10 [3,5,7,9,1,0,0,0,2,4] [] [] t109742 = true := by
  decide +kernel
def t109741 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t109741_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,0,0,2,4] [9] [] t109741 = true := by
  decide +kernel
def t70211 : CertTree := (.dual 2 [(1,p 0xd18c51638a1082)] [])
theorem t70211_ok : checkTreeNode 11 72 9 [3,0,0,0,1,0,8,5,2,4] [] [] t70211 = true := by
  decide +kernel
def t70210 : CertTree := (.dual 10003 [(667,p 0x2a49cc24e51a58e1882),(3333,p 0x1ce71638a1082),(667,p 0xe1084)] [])
theorem t70210_ok : checkTreeNode 11 72 9 [3,0,0,0,1,8,0,5,2,4] [] [] t70210 = true := by
  decide +kernel
def t70209 : CertTree := (.dual 2 [(1,p 0xf34631438a1082),(1,p 0x739c18c6)] [])
theorem t70209_ok : checkTreeNode 11 72 9 [3,0,0,8,1,0,0,5,2,4] [] [] t70209 = true := by
  decide +kernel
def t70208 : CertTree := (.branch false t109794 [(1,t109795),(3,t109796),(5,t109797),(6,t109798)])
theorem t70208_ok : checkTreeNode 11 72 9 [3,0,8,0,1,0,0,5,2,4] [] [] t70208 = true := by
  dsimp only [t70208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109794_ok,t109795_ok,t109796_ok,t109797_ok,t109798_ok]
  decide +kernel
def t70207 : CertTree := (.conflictDup 0 2 7 10)
theorem t70207_ok : checkTreeNode 11 72 9 [3,8,0,0,1,0,0,5,2,4] [] [] t70207 = true := by
  decide +kernel
def t70206 : CertTree := (.dual 30 [(1,p 0x55520c51e6962882),(2,p 0x5511cc51a5922082),(2,p 0x3cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70206_ok : checkTreeNode 11 72 9 [3,0,0,0,1,0,0,5,2,4] [8] [] t70206 = true := by
  decide +kernel
def t70205 : CertTree := (.branch false t109789 [(1,t109790),(2,t109791),(3,t109792),(7,t109793)])
theorem t70205_ok : checkTreeNode 11 72 9 [3,0,0,0,1,7,5,0,2,4] [] [] t70205 = true := by
  dsimp only [t70205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109789_ok,t109790_ok,t109791_ok,t109792_ok,t109793_ok]
  decide +kernel
def t70204 : CertTree := (.branch false t109784 [(1,t109785),(2,t109786),(5,t109787),(7,t109788)])
theorem t70204_ok : checkTreeNode 11 72 9 [3,0,0,7,1,0,5,0,2,4] [] [] t70204 = true := by
  dsimp only [t70204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109784_ok,t109785_ok,t109786_ok,t109787_ok,t109788_ok]
  decide +kernel
def t70203 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70203_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,5,8,2,4] [] [] t70203 = true := by
  decide +kernel
def t70202 : CertTree := (.advance 4 6 t109783)
theorem t70202_ok : checkTreeNode 11 72 9 [3,0,7,0,1,8,5,0,2,4] [] [] t70202 = true := by
  dsimp only [t70202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109783_ok]
  decide +kernel
def t70201 : CertTree := (.advance 3 5 t109782)
theorem t70201_ok : checkTreeNode 11 72 9 [3,0,7,8,1,0,5,0,2,4] [] [] t70201 = true := by
  dsimp only [t70201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109782_ok]
  decide +kernel
def t70200 : CertTree := (.branch false t109778 [(3,t109779),(5,t109780),(7,t109781)])
theorem t70200_ok : checkTreeNode 11 72 9 [3,8,7,0,1,0,5,0,2,4] [] [] t70200 = true := by
  dsimp only [t70200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109778_ok,t109779_ok,t109780_ok,t109781_ok]
  decide +kernel
def t70199 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70199_ok : checkTreeNode 11 72 9 [3,0,7,0,1,0,5,0,2,4] [8] [] t70199 = true := by
  decide +kernel
def t70198 : CertTree := (.conflictDup 0 2 7 9)
theorem t70198_ok : checkTreeNode 11 72 9 [3,7,0,0,1,0,5,8,2,4] [] [] t70198 = true := by
  decide +kernel
def t70197 : CertTree := (.advance 4 6 t109777)
theorem t70197_ok : checkTreeNode 11 72 9 [3,7,0,0,1,8,5,0,2,4] [] [] t70197 = true := by
  dsimp only [t70197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109777_ok]
  decide +kernel
def t70196 : CertTree := (.advance 3 5 t109776)
theorem t70196_ok : checkTreeNode 11 72 9 [3,7,0,8,1,0,5,0,2,4] [] [] t70196 = true := by
  dsimp only [t70196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109776_ok]
  decide +kernel
def t70195 : CertTree := (.branch false t109772 [(3,t109773),(5,t109774),(7,t109775)])
theorem t70195_ok : checkTreeNode 11 72 9 [3,7,8,0,1,0,5,0,2,4] [] [] t70195 = true := by
  dsimp only [t70195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109772_ok,t109773_ok,t109774_ok,t109775_ok]
  decide +kernel
def t70194 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70194_ok : checkTreeNode 11 72 9 [3,7,0,0,1,0,5,0,2,4] [8] [] t70194 = true := by
  decide +kernel
def t70193 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70193_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,8,7,2,4] [] [] t70193 = true := by
  decide +kernel
def t70192 : CertTree := (.conflictDup 4 6 7 9)
theorem t70192_ok : checkTreeNode 11 72 9 [3,0,5,0,1,8,0,7,2,4] [] [] t70192 = true := by
  decide +kernel
def t70191 : CertTree := (.conflictDup 2 4 7 10)
theorem t70191_ok : checkTreeNode 11 72 9 [3,0,5,8,1,0,0,7,2,4] [] [] t70191 = true := by
  decide +kernel
def t70190 : CertTree := (.conflictDup 1 3 7 10)
theorem t70190_ok : checkTreeNode 11 72 9 [3,8,5,0,1,0,0,7,2,4] [] [] t70190 = true := by
  decide +kernel
def t70189 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t70189_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,0,7,2,4] [8] [] t70189 = true := by
  decide +kernel
def t70188 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70188_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,7,8,2,4] [] [] t70188 = true := by
  decide +kernel
def t70187 : CertTree := (.advance 4 6 t109771)
theorem t70187_ok : checkTreeNode 11 72 9 [3,0,5,0,1,8,7,0,2,4] [] [] t70187 = true := by
  dsimp only [t70187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109771_ok]
  decide +kernel
def t70186 : CertTree := (.advance 3 5 t109770)
theorem t70186_ok : checkTreeNode 11 72 9 [3,0,5,8,1,0,7,0,2,4] [] [] t70186 = true := by
  dsimp only [t70186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109770_ok]
  decide +kernel
def t70185 : CertTree := (.branch false t109766 [(3,t109767),(5,t109768),(7,t109769)])
theorem t70185_ok : checkTreeNode 11 72 9 [3,8,5,0,1,0,7,0,2,4] [] [] t70185 = true := by
  dsimp only [t70185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109766_ok,t109767_ok,t109768_ok,t109769_ok]
  decide +kernel
def t70184 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70184_ok : checkTreeNode 11 72 9 [3,0,5,0,1,0,7,0,2,4] [8] [] t70184 = true := by
  decide +kernel
def t70183 : CertTree := (.branch false t109761 [(1,t109762),(3,t109763),(6,t109764),(7,t109765)])
theorem t70183_ok : checkTreeNode 11 72 9 [3,0,5,0,1,7,0,0,2,4] [] [] t70183 = true := by
  dsimp only [t70183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109761_ok,t109762_ok,t109763_ok,t109764_ok,t109765_ok]
  decide +kernel
def t70182 : CertTree := (.branch false t109756 [(1,t109757),(5,t109758),(6,t109759),(7,t109760)])
theorem t70182_ok : checkTreeNode 11 72 9 [3,0,5,7,1,0,0,0,2,4] [] [] t70182 = true := by
  dsimp only [t70182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109756_ok,t109757_ok,t109758_ok,t109759_ok,t109760_ok]
  decide +kernel
def t70181 : CertTree := (.conflictDup 0 2 7 9)
theorem t70181_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,0,8,2,4] [] [] t70181 = true := by
  decide +kernel
def t70180 : CertTree := (.branch false t109752 [(3,t109753),(5,t109754),(7,t109755)])
theorem t70180_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,8,0,2,4] [] [] t70180 = true := by
  dsimp only [t70180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109752_ok,t109753_ok,t109754_ok,t109755_ok]
  decide +kernel
def t70179 : CertTree := (.advance 4 6 t109751)
theorem t70179_ok : checkTreeNode 11 72 9 [3,7,5,0,1,8,0,0,2,4] [] [] t70179 = true := by
  dsimp only [t70179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109751_ok]
  decide +kernel
def t70178 : CertTree := (.dual 9999 [(1333,p 0xaaa78e62873103186),(667,p 0xa9e318c)] [])
theorem t70178_ok : checkTreeNode 11 72 9 [3,7,5,8,1,0,0,0,2,4] [] [] t70178 = true := by
  decide +kernel
def t70177 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t70177_ok : checkTreeNode 11 72 9 [3,7,5,0,1,0,0,0,2,4] [8] [] t70177 = true := by
  decide +kernel
def t70176 : CertTree := (.branch false t109746 [(2,t109747),(3,t109748),(5,t109749),(7,t109750)])
theorem t70176_ok : checkTreeNode 11 72 9 [3,5,0,0,1,0,7,0,2,4] [] [] t70176 = true := by
  dsimp only [t70176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109746_ok,t109747_ok,t109748_ok,t109749_ok,t109750_ok]
  decide +kernel
def t70175 : CertTree := (.branch false t109741 [(3,t109742),(5,t109743),(6,t109744),(7,t109745)])
theorem t70175_ok : checkTreeNode 11 72 9 [3,5,7,0,1,0,0,0,2,4] [] [] t70175 = true := by
  dsimp only [t70175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109741_ok,t109742_ok,t109743_ok,t109744_ok,t109745_ok]
  decide +kernel
def t38443 : CertTree := (.branch false t70206 [(1,t70207),(2,t70208),(3,t70209),(5,t70210),(6,t70211)])
theorem t38443_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,0,5,2,4] [] [] t38443 = true := by
  dsimp only [t38443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70206_ok,t70207_ok,t70208_ok,t70209_ok,t70210_ok,t70211_ok]
  decide +kernel
def t38442 : CertTree := (.dual 10001 [(741,p 0xf1cc51658e1882),(1111,p 0xf1cc51658e1082),(741,p 0xf18c51638e1082),(370,p 0x18c61638a1082),(370,p 0x10840a1082)] [])
theorem t38442_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,5,7,2,4] [] [] t38442 = true := by
  decide +kernel
def t38441 : CertTree := (.advance 4 6 t70205)
theorem t38441_ok : checkTreeNode 11 72 8 [3,0,0,0,1,7,5,0,2,4] [] [] t38441 = true := by
  dsimp only [t38441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70205_ok]
  decide +kernel
def t38440 : CertTree := (.advance 3 5 t70204)
theorem t38440_ok : checkTreeNode 11 72 8 [3,0,0,7,1,0,5,0,2,4] [] [] t38440 = true := by
  dsimp only [t38440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70204_ok]
  decide +kernel
def t38439 : CertTree := (.branch false t70199 [(1,t70200),(3,t70201),(5,t70202),(7,t70203)])
theorem t38439_ok : checkTreeNode 11 72 8 [3,0,7,0,1,0,5,0,2,4] [] [] t38439 = true := by
  dsimp only [t38439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70199_ok,t70200_ok,t70201_ok,t70202_ok,t70203_ok]
  decide +kernel
def t38438 : CertTree := (.branch false t70194 [(2,t70195),(3,t70196),(5,t70197),(7,t70198)])
theorem t38438_ok : checkTreeNode 11 72 8 [3,7,0,0,1,0,5,0,2,4] [] [] t38438 = true := by
  dsimp only [t38438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70194_ok,t70195_ok,t70196_ok,t70197_ok,t70198_ok]
  decide +kernel
def t38437 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t38437_ok : checkTreeNode 11 72 8 [3,0,0,0,1,0,5,0,2,4] [7] [] t38437 = true := by
  decide +kernel
def t38436 : CertTree := (.branch false t70189 [(1,t70190),(3,t70191),(5,t70192),(6,t70193)])
theorem t38436_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,7,2,4] [] [] t38436 = true := by
  dsimp only [t38436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70189_ok,t70190_ok,t70191_ok,t70192_ok,t70193_ok]
  decide +kernel
def t38435 : CertTree := (.branch false t70184 [(1,t70185),(3,t70186),(5,t70187),(7,t70188)])
theorem t38435_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,7,0,2,4] [] [] t38435 = true := by
  dsimp only [t38435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70184_ok,t70185_ok,t70186_ok,t70187_ok,t70188_ok]
  decide +kernel
def t38434 : CertTree := (.advance 4 6 t70183)
theorem t38434_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,0,0,2,4] [] [] t38434 = true := by
  dsimp only [t38434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70183_ok]
  decide +kernel
def t38433 : CertTree := (.advance 3 5 t70182)
theorem t38433_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,0,0,2,4] [] [] t38433 = true := by
  dsimp only [t38433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70182_ok]
  decide +kernel
def t38432 : CertTree := (.branch false t70177 [(3,t70178),(5,t70179),(6,t70180),(7,t70181)])
theorem t38432_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,0,0,2,4] [] [] t38432 = true := by
  dsimp only [t38432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70177_ok,t70178_ok,t70179_ok,t70180_ok,t70181_ok]
  decide +kernel
def t38431 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t38431_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,0,0,2,4] [7] [] t38431 = true := by
  decide +kernel
def t38430 : CertTree := (.dual 4 [(1,p 0x2668c628b1c318818c2),(1,p 0x3cd18c51618c6)] [])
theorem t38430_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,0,7,2,4] [] [] t38430 = true := by
  decide +kernel
def t38429 : CertTree := (.advance 0 2 t70176)
theorem t38429_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,7,0,2,4] [] [] t38429 = true := by
  dsimp only [t38429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70176_ok]
  decide +kernel
def t38428 : CertTree := (.conflictDup 0 2 4 6)
theorem t38428_ok : checkTreeNode 11 72 8 [3,5,0,0,1,7,0,0,2,4] [] [] t38428 = true := by
  decide +kernel
def t38427 : CertTree := (.conflictDup 0 2 3 5)
theorem t38427_ok : checkTreeNode 11 72 8 [3,5,0,7,1,0,0,0,2,4] [] [] t38427 = true := by
  decide +kernel
def t38426 : CertTree := (.advance 0 2 t70175)
theorem t38426_ok : checkTreeNode 11 72 8 [3,5,7,0,1,0,0,0,2,4] [] [] t38426 = true := by
  dsimp only [t38426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70175_ok]
  decide +kernel
def t38425 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t38425_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,0,0,2,4] [7] [] t38425 = true := by
  decide +kernel
def t18407 : CertTree := (.advance 7 9 t38443)
theorem t18407_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,0,5,2,4] [] [] t18407 = true := by
  dsimp only [t18407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38443_ok]
  decide +kernel
def t18406 : CertTree := (.branch false t38437 [(1,t38438),(2,t38439),(3,t38440),(5,t38441),(7,t38442)])
theorem t18406_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,5,0,2,4] [] [] t18406 = true := by
  dsimp only [t18406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38437_ok,t38438_ok,t38439_ok,t38440_ok,t38441_ok,t38442_ok]
  decide +kernel
def t18405 : CertTree := (.branch false t38431 [(1,t38432),(3,t38433),(5,t38434),(6,t38435),(7,t38436)])
theorem t18405_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,0,0,2,4] [] [] t18405 = true := by
  dsimp only [t18405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38431_ok,t38432_ok,t38433_ok,t38434_ok,t38435_ok,t38436_ok]
  decide +kernel
def t18404 : CertTree := (.branch false t38425 [(2,t38426),(3,t38427),(5,t38428),(6,t38429),(7,t38430)])
theorem t18404_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,0,0,2,4] [] [] t18404 = true := by
  dsimp only [t18404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38425_ok,t38426_ok,t38427_ok,t38428_ok,t38429_ok,t38430_ok]
  decide +kernel
def t6680 : CertTree := (.advance 8 10 t18407)
theorem t6680_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,5,2,4] [] [] t6680 = true := by
  dsimp only [t6680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18407_ok]
  decide +kernel
def t6679 : CertTree := (.advance 8 10 t18406)
theorem t6679_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,5,0,2,4] [] [] t6679 = true := by
  dsimp only [t6679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18406_ok]
  decide +kernel
def t6678 : CertTree := (.conflictDup 4 6 8 10)
theorem t6678_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,0,0,2,4] [] [] t6678 = true := by
  decide +kernel
def t6677 : CertTree := (.conflictDup 3 5 8 10)
theorem t6677_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,0,0,2,4] [] [] t6677 = true := by
  decide +kernel
def t6676 : CertTree := (.advance 8 10 t18405)
theorem t6676_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,0,0,2,4] [] [] t6676 = true := by
  dsimp only [t6676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18405_ok]
  decide +kernel
def t6675 : CertTree := (.advance 8 10 t18404)
theorem t6675_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,0,0,2,4] [] [] t6675 = true := by
  dsimp only [t6675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18404_ok]
  decide +kernel
def t6674 : CertTree := (.dual 30 [(1,p 0x1555520c51e6962882),(2,p 0x155511cc51a5922082),(2,p 0x153cf18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6674_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,0,0,2,4] [5] [] t6674 = true := by
  decide +kernel
def t1917 : CertTree := (.dual 30 [(1,p 0x2aaaa418a3cd2cb),(2,p 0x2aaa2398a34b249),(2,p 0x2a79e318a2c71c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t1917_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,0,0,2,3] [4] [] t1917 = true := by
  decide +kernel
def t1892 : CertTree := (.branch false t6674 [(1,t6675),(2,t6676),(3,t6677),(5,t6678),(6,t6679),(7,t6680)])
theorem t1892_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,0,0,2,4] [] [] t1892 = true := by
  dsimp only [t1892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6674_ok,t6675_ok,t6676_ok,t6677_ok,t6678_ok,t6679_ok,t6680_ok]
  decide +kernel
end Pure11L72
