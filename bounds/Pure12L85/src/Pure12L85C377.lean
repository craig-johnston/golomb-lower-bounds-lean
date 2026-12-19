import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206309 : CertTree := (.conflictDup 4 6 7 9)
theorem t206309_ok : checkTreeNode 12 85 15 [1,5,0,8,13,4,11,14,3,7,2] [] [] t206309 = true := by
  decide +kernel
def t206308 : CertTree := (.conflictDup 0 4 4 7)
theorem t206308_ok : checkTreeNode 12 85 15 [1,5,14,8,13,4,11,0,3,7,2] [] [] t206308 = true := by
  decide +kernel
def t206307 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206307_ok : checkTreeNode 12 85 15 [1,5,0,8,13,4,11,0,3,7,2] [14] [] t206307 = true := by
  decide +kernel
def t206306 : CertTree := (.conflictDup 1 4 7 11)
theorem t206306_ok : checkTreeNode 12 85 15 [1,5,13,8,0,4,11,14,3,7,2] [] [] t206306 = true := by
  decide +kernel
def t206305 : CertTree := (.conflictDup 1 3 4 6)
theorem t206305_ok : checkTreeNode 12 85 15 [1,5,13,8,14,4,11,0,3,7,2] [] [] t206305 = true := by
  decide +kernel
def t206304 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206304_ok : checkTreeNode 12 85 15 [1,5,13,8,0,4,11,0,3,7,2] [14] [] t206304 = true := by
  decide +kernel
def t206303 : CertTree := (.conflictDup 5 7 7 9)
theorem t206303_ok : checkTreeNode 12 85 15 [1,5,0,8,11,4,13,14,3,7,2] [] [] t206303 = true := by
  decide +kernel
def t206302 : CertTree := (.conflictDup 0 4 4 7)
theorem t206302_ok : checkTreeNode 12 85 15 [1,5,14,8,11,4,13,0,3,7,2] [] [] t206302 = true := by
  decide +kernel
def t206301 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t206301_ok : checkTreeNode 12 85 15 [1,5,0,8,11,4,13,0,3,7,2] [14] [] t206301 = true := by
  decide +kernel
def t196890 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t196890_ok : checkTreeNode 12 85 14 [1,0,5,7,0,4,10,13,3,6,2] [] [] t196890 = true := by
  decide +kernel
def t196889 : CertTree := (.dual 16 [(2,p 0x2e4a0e2106122082),(1,p 0x25080e1882)] [])
theorem t196889_ok : checkTreeNode 12 85 14 [1,0,5,7,13,4,10,0,3,6,2] [] [] t196889 = true := by
  decide +kernel
def t196888 : CertTree := (.conflictDup 0 2 5 7)
theorem t196888_ok : checkTreeNode 12 85 14 [1,13,5,7,0,4,10,0,3,6,2] [] [] t196888 = true := by
  decide +kernel
def t196887 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t196887_ok : checkTreeNode 12 85 14 [1,0,5,7,0,4,10,0,3,6,2] [13] [] t196887 = true := by
  decide +kernel
def t196886 : CertTree := (.dual 1 [(1,p 0x529418c6)] [])
theorem t196886_ok : checkTreeNode 12 85 14 [1,5,0,8,0,4,11,13,3,7,2] [] [] t196886 = true := by
  decide +kernel
def t196885 : CertTree := (.branch false t206307 [(2,t206308),(7,t206309)])
theorem t196885_ok : checkTreeNode 12 85 14 [1,5,0,8,13,4,11,0,3,7,2] [] [] t196885 = true := by
  dsimp only [t196885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206307_ok,t206308_ok,t206309_ok]
  decide +kernel
def t196884 : CertTree := (.branch false t206304 [(4,t206305),(7,t206306)])
theorem t196884_ok : checkTreeNode 12 85 14 [1,5,13,8,0,4,11,0,3,7,2] [] [] t196884 = true := by
  dsimp only [t196884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206304_ok,t206305_ok,t206306_ok]
  decide +kernel
def t196883 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t196883_ok : checkTreeNode 12 85 14 [1,5,0,8,0,4,11,0,3,7,2] [13] [] t196883 = true := by
  decide +kernel
def t196882 : CertTree := (.conflictDup 3 6 7 10)
theorem t196882_ok : checkTreeNode 12 85 14 [1,5,0,8,11,4,0,13,3,7,2] [] [] t196882 = true := by
  decide +kernel
def t196881 : CertTree := (.branch false t206301 [(2,t206302),(7,t206303)])
theorem t196881_ok : checkTreeNode 12 85 14 [1,5,0,8,11,4,13,0,3,7,2] [] [] t196881 = true := by
  dsimp only [t196881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206301_ok,t206302_ok,t206303_ok]
  decide +kernel
def t196880 : CertTree := (.conflictDup 0 3 3 5)
theorem t196880_ok : checkTreeNode 12 85 14 [1,5,13,8,11,4,0,0,3,7,2] [] [] t196880 = true := by
  decide +kernel
def t196879 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t196879_ok : checkTreeNode 12 85 14 [1,5,0,8,11,4,0,0,3,7,2] [13] [] t196879 = true := by
  decide +kernel
def t176900 : CertTree := (.branch false t196887 [(1,t196888),(4,t196889),(7,t196890)])
theorem t176900_ok : checkTreeNode 12 85 13 [1,0,5,7,0,4,10,0,3,6,2] [] [] t176900 = true := by
  dsimp only [t176900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196887_ok,t196888_ok,t196889_ok,t196890_ok]
  decide +kernel
def t176899 : CertTree := (.branch false t196883 [(2,t196884),(4,t196885),(7,t196886)])
theorem t176899_ok : checkTreeNode 12 85 13 [1,5,0,8,0,4,11,0,3,7,2] [] [] t176899 = true := by
  dsimp only [t176899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196883_ok,t196884_ok,t196885_ok,t196886_ok]
  decide +kernel
def t176898 : CertTree := (.branch false t196879 [(2,t196880),(6,t196881),(7,t196882)])
theorem t176898_ok : checkTreeNode 12 85 13 [1,5,0,8,11,4,0,0,3,7,2] [] [] t176898 = true := by
  dsimp only [t176898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196879_ok,t196880_ok,t196881_ok,t196882_ok]
  decide +kernel
def t143712 : CertTree := (.advance 2 4 t176900)
theorem t143712_ok : checkTreeNode 12 85 12 [1,0,5,7,0,4,10,0,3,6,2] [] [] t143712 = true := by
  dsimp only [t143712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176900_ok]
  decide +kernel
def t143711 : CertTree := (.dual 1 [(1,p 0xe738529418c6)] [])
theorem t143711_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,0,11,3,7,2] [] [] t143711 = true := by
  decide +kernel
def t143710 : CertTree := (.advance 8 11 t176899)
theorem t143710_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,11,0,3,7,2] [] [] t143710 = true := by
  dsimp only [t143710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176899_ok]
  decide +kernel
def t143709 : CertTree := (.advance 8 11 t176898)
theorem t143709_ok : checkTreeNode 12 85 12 [1,5,0,8,11,4,0,0,3,7,2] [] [] t143709 = true := by
  dsimp only [t143709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176898_ok]
  decide +kernel
def t143708 : CertTree := (.dual 4 [(1,p 0x4cf1ce61a2948),(1,p 0x133c7398294a)] [])
theorem t143708_ok : checkTreeNode 12 85 12 [1,5,11,8,0,4,0,0,3,7,2] [] [] t143708 = true := by
  decide +kernel
def t143707 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t143707_ok : checkTreeNode 12 85 12 [1,5,0,8,0,4,0,0,3,7,2] [11] [] t143707 = true := by
  decide +kernel
def t143706 : CertTree := (.conflictDup 3 6 7 10)
theorem t143706_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,0,7,3,11,2] [] [] t143706 = true := by
  decide +kernel
def t143705 : CertTree := (.conflictDup 3 6 6 9)
theorem t143705_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,11,7,3,0,2] [] [] t143705 = true := by
  decide +kernel
def t143704 : CertTree := (.conflictDup 0 3 3 5)
theorem t143704_ok : checkTreeNode 12 85 12 [1,5,11,9,8,4,0,7,3,0,2] [] [] t143704 = true := by
  decide +kernel
def t143703 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143703_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,0,7,3,0,2] [11] [] t143703 = true := by
  decide +kernel
def t143702 : CertTree := (.conflictDup 1 3 8 10)
theorem t143702_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,0,7,3,11,2] [] [] t143702 = true := by
  decide +kernel
def t143701 : CertTree := (.conflictDup 0 3 5 7)
theorem t143701_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,11,7,3,0,2] [] [] t143701 = true := by
  decide +kernel
def t143700 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t143700_ok : checkTreeNode 12 85 12 [1,5,9,11,8,4,0,7,3,0,2] [] [] t143700 = true := by
  decide +kernel
def t143699 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143699_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,0,7,3,0,2] [11] [] t143699 = true := by
  decide +kernel
def t143698 : CertTree := (.conflictDup 4 6 9 11)
theorem t143698_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,0,7,3,11,2] [] [] t143698 = true := by
  decide +kernel
def t143697 : CertTree := (.conflictDup 3 6 6 9)
theorem t143697_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,11,7,3,0,2] [] [] t143697 = true := by
  decide +kernel
def t143696 : CertTree := (.conflictDup 0 3 3 5)
theorem t143696_ok : checkTreeNode 12 85 12 [1,5,11,8,9,4,0,7,3,0,2] [] [] t143696 = true := by
  decide +kernel
def t143695 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143695_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,0,7,3,0,2] [11] [] t143695 = true := by
  decide +kernel
def t104660 : CertTree := (.dual 10002 [(357,p 0x1724e622314814a3122082),(1072,p 0x1320e61e314814a3122082),(357,p 0x18a50a1082),(357,p 0x14a50a1082)] [])
theorem t104660_ok : checkTreeNode 12 85 11 [1,0,5,7,0,4,0,10,3,6,2] [] [] t104660 = true := by
  decide +kernel
def t104659 : CertTree := (.advance 8 11 t143712)
theorem t104659_ok : checkTreeNode 12 85 11 [1,0,5,7,0,4,10,0,3,6,2] [] [] t104659 = true := by
  dsimp only [t104659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143712_ok]
  decide +kernel
def t104658 : CertTree := (.dual 10001 [(60,p 0x2e990730739439c81ce3162882),(181,p 0x2e990730739439c81ce3122082),(964,p 0xba641cc1ce5122082),(60,p 0xaa641cc1ce5122082),(181,p 0x9a241cc1ce5122082),(120,p 0x4511ce6122082),(121,p 0x4511ce60e1882)] [])
theorem t104658_ok : checkTreeNode 12 85 11 [1,0,5,7,10,4,0,0,3,6,2] [] [] t104658 = true := by
  decide +kernel
def t104657 : CertTree := (.conflictDup 0 2 8 11)
theorem t104657_ok : checkTreeNode 12 85 11 [1,10,5,7,0,4,0,0,3,6,2] [] [] t104657 = true := by
  decide +kernel
def t104656 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t104656_ok : checkTreeNode 12 85 11 [1,0,5,7,0,4,0,0,3,6,2] [10] [] t104656 = true := by
  decide +kernel
def t104655 : CertTree := (.branch false t143707 [(2,t143708),(4,t143709),(6,t143710),(7,t143711)])
theorem t104655_ok : checkTreeNode 12 85 11 [1,5,0,8,0,4,0,0,3,7,2] [] [] t104655 = true := by
  dsimp only [t104655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143707_ok,t143708_ok,t143709_ok,t143710_ok,t143711_ok]
  decide +kernel
def t104654 : CertTree := (.branch false t143703 [(2,t143704),(6,t143705),(9,t143706)])
theorem t104654_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,0,7,3,0,2] [] [] t104654 = true := by
  dsimp only [t104654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143703_ok,t143704_ok,t143705_ok,t143706_ok]
  decide +kernel
def t104653 : CertTree := (.branch false t143699 [(3,t143700),(6,t143701),(9,t143702)])
theorem t104653_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,0,7,3,0,2] [] [] t104653 = true := by
  dsimp only [t104653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143699_ok,t143700_ok,t143701_ok,t143702_ok]
  decide +kernel
def t104652 : CertTree := (.branch false t143695 [(2,t143696),(6,t143697),(9,t143698)])
theorem t104652_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,0,7,3,0,2] [] [] t104652 = true := by
  dsimp only [t104652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143695_ok,t143696_ok,t143697_ok,t143698_ok]
  decide +kernel
def t104651 : CertTree := (.conflictDup 4 6 9 11)
theorem t104651_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,7,0,3,10,2] [] [] t104651 = true := by
  decide +kernel
def t104650 : CertTree := (.conflictDup 3 5 6 8)
theorem t104650_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,7,10,3,0,2] [] [] t104650 = true := by
  decide +kernel
def t104649 : CertTree := (.conflictDup 2 4 4 7)
theorem t104649_ok : checkTreeNode 12 85 11 [1,5,10,9,8,4,7,0,3,0,2] [] [] t104649 = true := by
  decide +kernel
def t104648 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104648_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,7,0,3,0,2] [10] [] t104648 = true := by
  decide +kernel
def t104647 : CertTree := (.conflictDup 4 6 9 11)
theorem t104647_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,7,0,3,10,2] [] [] t104647 = true := by
  decide +kernel
def t104646 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t104646_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,7,10,3,0,2] [] [] t104646 = true := by
  decide +kernel
def t104645 : CertTree := (.conflictDup 2 4 4 7)
theorem t104645_ok : checkTreeNode 12 85 11 [1,5,9,10,8,4,7,0,3,0,2] [] [] t104645 = true := by
  decide +kernel
def t104644 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104644_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,7,0,3,0,2] [10] [] t104644 = true := by
  decide +kernel
def t104643 : CertTree := (.conflictDup 4 6 8 10)
theorem t104643_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,7,0,3,10,2] [] [] t104643 = true := by
  decide +kernel
def t104642 : CertTree := (.conflictDup 4 6 7 9)
theorem t104642_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,7,10,3,0,2] [] [] t104642 = true := by
  decide +kernel
def t104641 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t104641_ok : checkTreeNode 12 85 11 [1,5,10,8,9,4,7,0,3,0,2] [] [] t104641 = true := by
  decide +kernel
def t104640 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104640_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,7,0,3,0,2] [10] [] t104640 = true := by
  decide +kernel
def t104639 : CertTree := (.conflictDup 0 3 8 11)
theorem t104639_ok : checkTreeNode 12 85 11 [1,5,9,8,0,4,7,0,3,10,2] [] [] t104639 = true := by
  decide +kernel
def t104638 : CertTree := (.conflictDup 2 4 6 8)
theorem t104638_ok : checkTreeNode 12 85 11 [1,5,9,8,0,4,7,10,3,0,2] [] [] t104638 = true := by
  decide +kernel
def t104637 : CertTree := (.conflictDup 1 3 4 6)
theorem t104637_ok : checkTreeNode 12 85 11 [1,5,9,8,10,4,7,0,3,0,2] [] [] t104637 = true := by
  decide +kernel
def t104636 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t104636_ok : checkTreeNode 12 85 11 [1,5,9,8,0,4,7,0,3,0,2] [10] [] t104636 = true := by
  decide +kernel
def t104635 : CertTree := (.conflictDup 1 3 8 10)
theorem t104635_ok : checkTreeNode 12 85 11 [1,5,8,9,0,4,7,0,3,10,2] [] [] t104635 = true := by
  decide +kernel
def t104634 : CertTree := (.conflictDup 1 3 7 9)
theorem t104634_ok : checkTreeNode 12 85 11 [1,5,8,9,0,4,7,10,3,0,2] [] [] t104634 = true := by
  decide +kernel
def t104633 : CertTree := (.conflictDup 0 3 4 6)
theorem t104633_ok : checkTreeNode 12 85 11 [1,5,8,9,10,4,7,0,3,0,2] [] [] t104633 = true := by
  decide +kernel
def t104632 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t104632_ok : checkTreeNode 12 85 11 [1,5,8,9,0,4,7,0,3,0,2] [10] [] t104632 = true := by
  decide +kernel
def t104631 : CertTree := (.conflictDup 5 7 9 11)
theorem t104631_ok : checkTreeNode 12 85 11 [1,5,0,9,7,4,8,0,3,10,2] [] [] t104631 = true := by
  decide +kernel
def t104630 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t104630_ok : checkTreeNode 12 85 11 [1,5,0,9,7,4,8,10,3,0,2] [] [] t104630 = true := by
  decide +kernel
def t104629 : CertTree := (.conflictDup 2 4 4 7)
theorem t104629_ok : checkTreeNode 12 85 11 [1,5,10,9,7,4,8,0,3,0,2] [] [] t104629 = true := by
  decide +kernel
def t104628 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104628_ok : checkTreeNode 12 85 11 [1,5,0,9,7,4,8,0,3,0,2] [10] [] t104628 = true := by
  decide +kernel
def t104627 : CertTree := (.conflictDup 5 7 9 11)
theorem t104627_ok : checkTreeNode 12 85 11 [1,5,9,0,7,4,8,0,3,10,2] [] [] t104627 = true := by
  decide +kernel
def t104626 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t104626_ok : checkTreeNode 12 85 11 [1,5,9,0,7,4,8,10,3,0,2] [] [] t104626 = true := by
  decide +kernel
def t104625 : CertTree := (.conflictDup 2 4 4 7)
theorem t104625_ok : checkTreeNode 12 85 11 [1,5,9,10,7,4,8,0,3,0,2] [] [] t104625 = true := by
  decide +kernel
def t104624 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t104624_ok : checkTreeNode 12 85 11 [1,5,9,0,7,4,8,0,3,0,2] [10] [] t104624 = true := by
  decide +kernel
def t104623 : CertTree := (.conflictDup 7 9 9 11)
theorem t104623_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,0,9,3,10,2] [] [] t104623 = true := by
  decide +kernel
def t104622 : CertTree := (.conflictDup 3 6 6 8)
theorem t104622_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,10,9,3,0,2] [] [] t104622 = true := by
  decide +kernel
def t104621 : CertTree := (.conflictDup 1 3 3 5)
theorem t104621_ok : checkTreeNode 12 85 11 [1,5,10,8,7,4,0,9,3,0,2] [] [] t104621 = true := by
  decide +kernel
def t104620 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104620_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,0,9,3,0,2] [10] [] t104620 = true := by
  decide +kernel
def t104619 : CertTree := (.conflictDup 3 5 8 11)
theorem t104619_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,9,0,3,10,2] [] [] t104619 = true := by
  decide +kernel
def t104618 : CertTree := (.conflictDup 5 7 7 9)
theorem t104618_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,9,10,3,0,2] [] [] t104618 = true := by
  decide +kernel
def t104617 : CertTree := (.conflictDup 1 3 3 5)
theorem t104617_ok : checkTreeNode 12 85 11 [1,5,10,8,7,4,9,0,3,0,2] [] [] t104617 = true := by
  decide +kernel
def t104616 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104616_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,9,0,3,0,2] [10] [] t104616 = true := by
  decide +kernel
def t104615 : CertTree := (.conflictDup 7 9 9 11)
theorem t104615_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,0,9,3,10,2] [] [] t104615 = true := by
  decide +kernel
def t104614 : CertTree := (.conflictDup 0 3 5 7)
theorem t104614_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,10,9,3,0,2] [] [] t104614 = true := by
  decide +kernel
def t104613 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t104613_ok : checkTreeNode 12 85 11 [1,5,8,10,7,4,0,9,3,0,2] [] [] t104613 = true := by
  decide +kernel
def t104612 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t104612_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,0,9,3,0,2] [10] [] t104612 = true := by
  decide +kernel
def t104611 : CertTree := (.conflictDup 4 6 8 10)
theorem t104611_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,8,3,10,2] [] [] t104611 = true := by
  decide +kernel
def t104610 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t104610_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,10,8,3,0,2] [] [] t104610 = true := by
  decide +kernel
def t104609 : CertTree := (.conflictDup 0 3 3 5)
theorem t104609_ok : checkTreeNode 12 85 11 [1,5,10,7,9,4,0,8,3,0,2] [] [] t104609 = true := by
  decide +kernel
def t104608 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t104608_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,8,3,0,2] [10] [] t104608 = true := by
  decide +kernel
def t104607 : CertTree := (.conflictDup 5 7 9 11)
theorem t104607_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,8,0,3,10,2] [] [] t104607 = true := by
  decide +kernel
def t104606 : CertTree := (.conflictDup 4 6 7 9)
theorem t104606_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,8,10,3,0,2] [] [] t104606 = true := by
  decide +kernel
def t104605 : CertTree := (.conflictDup 0 3 3 5)
theorem t104605_ok : checkTreeNode 12 85 11 [1,5,10,7,9,4,8,0,3,0,2] [] [] t104605 = true := by
  decide +kernel
def t104604 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104604_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,8,0,3,0,2] [10] [] t104604 = true := by
  decide +kernel
def t104603 : CertTree := (.conflictDup 5 7 9 11)
theorem t104603_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,8,0,3,10,2] [] [] t104603 = true := by
  decide +kernel
def t104602 : CertTree := (.conflictDup 1 4 6 9)
theorem t104602_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,8,10,3,0,2] [] [] t104602 = true := by
  decide +kernel
def t104601 : CertTree := (.conflictDup 0 4 4 7)
theorem t104601_ok : checkTreeNode 12 85 11 [1,5,9,7,10,4,8,0,3,0,2] [] [] t104601 = true := by
  decide +kernel
def t104600 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t104600_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,8,0,3,0,2] [10] [] t104600 = true := by
  decide +kernel
def t104599 : CertTree := (.conflictDup 4 6 9 11)
theorem t104599_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,9,0,3,10,2] [] [] t104599 = true := by
  decide +kernel
def t104598 : CertTree := (.conflictDup 5 7 7 9)
theorem t104598_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,9,10,3,0,2] [] [] t104598 = true := by
  decide +kernel
def t104597 : CertTree := (.conflictDup 1 3 3 5)
theorem t104597_ok : checkTreeNode 12 85 11 [1,5,10,7,8,4,9,0,3,0,2] [] [] t104597 = true := by
  decide +kernel
def t104596 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t104596_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,9,0,3,0,2] [10] [] t104596 = true := by
  decide +kernel
def t66841 : CertTree := (.branch false t104656 [(1,t104657),(4,t104658),(6,t104659),(7,t104660)])
theorem t66841_ok : checkTreeNode 12 85 10 [1,0,5,7,0,4,0,0,3,6,2] [] [] t66841 = true := by
  dsimp only [t66841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104656_ok,t104657_ok,t104658_ok,t104659_ok,t104660_ok]
  decide +kernel
def t66840 : CertTree := (.conflictDup 1 3 8 10)
theorem t66840_ok : checkTreeNode 12 85 10 [1,7,5,0,0,4,6,0,3,9,2] [] [] t66840 = true := by
  decide +kernel
def t66839 : CertTree := (.conflictDup 1 3 7 9)
theorem t66839_ok : checkTreeNode 12 85 10 [1,7,5,0,0,4,6,9,3,0,2] [] [] t66839 = true := by
  decide +kernel
def t66838 : CertTree := (.conflictDup 0 3 4 6)
theorem t66838_ok : checkTreeNode 12 85 10 [1,7,5,0,9,4,6,0,3,0,2] [] [] t66838 = true := by
  decide +kernel
def t66837 : CertTree := (.dual 8 [(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a49321071e2948)] [])
theorem t66837_ok : checkTreeNode 12 85 10 [1,7,5,9,0,4,6,0,3,0,2] [] [] t66837 = true := by
  decide +kernel
def t66836 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66836_ok : checkTreeNode 12 85 10 [1,7,5,0,0,4,6,0,3,0,2] [9] [] t66836 = true := by
  decide +kernel
def t66835 : CertTree := (.conflictDup 1 3 8 10)
theorem t66835_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,0,3,9,2] [] [] t66835 = true := by
  decide +kernel
def t66834 : CertTree := (.conflictDup 1 3 7 9)
theorem t66834_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,9,3,0,2] [] [] t66834 = true := by
  decide +kernel
def t66833 : CertTree := (.conflictDup 0 3 5 7)
theorem t66833_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,9,0,3,0,2] [] [] t66833 = true := by
  decide +kernel
def t66832 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66832_ok : checkTreeNode 12 85 10 [1,7,5,9,6,4,0,0,3,0,2] [] [] t66832 = true := by
  decide +kernel
def t66831 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66831_ok : checkTreeNode 12 85 10 [1,7,5,0,6,4,0,0,3,0,2] [9] [] t66831 = true := by
  decide +kernel
def t66830 : CertTree := (.advance 8 10 t104655)
theorem t66830_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,0,3,7,2] [] [] t66830 = true := by
  dsimp only [t66830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104655_ok]
  decide +kernel
def t66829 : CertTree := (.conflictDup 4 6 8 10)
theorem t66829_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,7,3,9,2] [] [] t66829 = true := by
  decide +kernel
def t66828 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t66828_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,9,7,3,0,2] [] [] t66828 = true := by
  decide +kernel
def t66827 : CertTree := (.advance 7 9 t104654)
theorem t66827_ok : checkTreeNode 12 85 10 [1,5,0,9,8,4,0,7,3,0,2] [] [] t66827 = true := by
  dsimp only [t66827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104654_ok]
  decide +kernel
def t66826 : CertTree := (.advance 7 9 t104653)
theorem t66826_ok : checkTreeNode 12 85 10 [1,5,9,0,8,4,0,7,3,0,2] [] [] t66826 = true := by
  dsimp only [t66826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104653_ok]
  decide +kernel
def t66825 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t66825_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,7,3,0,2] [9] [] t66825 = true := by
  decide +kernel
def t66824 : CertTree := (.dual 10002 [(1667,p 0x1324e61a314824418820c2),(3333,p 0x294a)] [])
theorem t66824_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,7,3,9,2] [] [] t66824 = true := by
  decide +kernel
def t66823 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t66823_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,9,7,3,0,2] [] [] t66823 = true := by
  decide +kernel
def t66822 : CertTree := (.advance 7 9 t104652)
theorem t66822_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,0,7,3,0,2] [] [] t66822 = true := by
  dsimp only [t66822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104652_ok]
  decide +kernel
def t66821 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66821_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,0,7,3,0,2] [] [] t66821 = true := by
  decide +kernel
def t66820 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66820_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,7,3,0,2] [9] [] t66820 = true := by
  decide +kernel
def t66819 : CertTree := (.conflictDup 0 3 8 11)
theorem t66819_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,7,3,9,2] [] [] t66819 = true := by
  decide +kernel
def t66818 : CertTree := (.conflictDup 1 3 5 7)
theorem t66818_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,9,7,3,0,2] [] [] t66818 = true := by
  decide +kernel
def t66817 : CertTree := (.conflictDup 1 3 4 6)
theorem t66817_ok : checkTreeNode 12 85 10 [1,5,8,0,9,4,0,7,3,0,2] [] [] t66817 = true := by
  decide +kernel
def t66816 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66816_ok : checkTreeNode 12 85 10 [1,5,8,9,0,4,0,7,3,0,2] [] [] t66816 = true := by
  decide +kernel
def t66815 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t66815_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,7,3,0,2] [9] [] t66815 = true := by
  decide +kernel
def t66814 : CertTree := (.conflictDup 5 7 9 11)
theorem t66814_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,7,0,3,9,2] [] [] t66814 = true := by
  decide +kernel
def t66813 : CertTree := (.conflictDup 4 6 7 9)
theorem t66813_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,7,9,3,0,2] [] [] t66813 = true := by
  decide +kernel
def t66812 : CertTree := (.branch false t104648 [(2,t104649),(7,t104650),(9,t104651)])
theorem t66812_ok : checkTreeNode 12 85 10 [1,5,0,9,8,4,7,0,3,0,2] [] [] t66812 = true := by
  dsimp only [t66812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104648_ok,t104649_ok,t104650_ok,t104651_ok]
  decide +kernel
def t66811 : CertTree := (.branch false t104644 [(3,t104645),(7,t104646),(9,t104647)])
theorem t66811_ok : checkTreeNode 12 85 10 [1,5,9,0,8,4,7,0,3,0,2] [] [] t66811 = true := by
  dsimp only [t66811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104644_ok,t104645_ok,t104646_ok,t104647_ok]
  decide +kernel
def t66810 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66810_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,7,0,3,0,2] [9] [] t66810 = true := by
  decide +kernel
def t66809 : CertTree := (.conflictDup 5 7 9 11)
theorem t66809_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,0,3,9,2] [] [] t66809 = true := by
  decide +kernel
def t66808 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66808_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,9,3,0,2] [] [] t66808 = true := by
  decide +kernel
def t66807 : CertTree := (.branch false t104640 [(2,t104641),(7,t104642),(9,t104643)])
theorem t66807_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,7,0,3,0,2] [] [] t66807 = true := by
  dsimp only [t66807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104640_ok,t104641_ok,t104642_ok,t104643_ok]
  decide +kernel
def t66806 : CertTree := (.branch false t104636 [(4,t104637),(7,t104638),(9,t104639)])
theorem t66806_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,7,0,3,0,2] [] [] t66806 = true := by
  dsimp only [t66806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104636_ok,t104637_ok,t104638_ok,t104639_ok]
  decide +kernel
def t66805 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66805_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,0,3,0,2] [9] [] t66805 = true := by
  decide +kernel
def t66804 : CertTree := (.conflictDup 5 7 9 11)
theorem t66804_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,7,0,3,9,2] [] [] t66804 = true := by
  decide +kernel
def t66803 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472278c41852082902),(1,p 0x2e5a922d481e68a41842082102),(2,p 0x2e5a922d481e68841842082102),(3,p 0x172d491a2908),(1,p 0x2d4a162108)] [])
theorem t66803_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,7,9,3,0,2] [] [] t66803 = true := by
  decide +kernel
def t66802 : CertTree := (.conflictDup 1 3 4 6)
theorem t66802_ok : checkTreeNode 12 85 10 [1,5,8,0,9,4,7,0,3,0,2] [] [] t66802 = true := by
  decide +kernel
def t66801 : CertTree := (.branch false t104632 [(4,t104633),(7,t104634),(9,t104635)])
theorem t66801_ok : checkTreeNode 12 85 10 [1,5,8,9,0,4,7,0,3,0,2] [] [] t66801 = true := by
  dsimp only [t66801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104632_ok,t104633_ok,t104634_ok,t104635_ok]
  decide +kernel
def t66800 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t66800_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,7,0,3,0,2] [9] [] t66800 = true := by
  decide +kernel
def t66799 : CertTree := (.conflictDup 4 6 9 11)
theorem t66799_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,8,0,3,9,2] [] [] t66799 = true := by
  decide +kernel
def t66798 : CertTree := (.conflictDup 5 7 7 9)
theorem t66798_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,8,9,3,0,2] [] [] t66798 = true := by
  decide +kernel
def t66797 : CertTree := (.branch false t104628 [(2,t104629),(7,t104630),(9,t104631)])
theorem t66797_ok : checkTreeNode 12 85 10 [1,5,0,9,7,4,8,0,3,0,2] [] [] t66797 = true := by
  dsimp only [t66797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104628_ok,t104629_ok,t104630_ok,t104631_ok]
  decide +kernel
def t66796 : CertTree := (.branch false t104624 [(3,t104625),(7,t104626),(9,t104627)])
theorem t66796_ok : checkTreeNode 12 85 10 [1,5,9,0,7,4,8,0,3,0,2] [] [] t66796 = true := by
  dsimp only [t66796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104624_ok,t104625_ok,t104626_ok,t104627_ok]
  decide +kernel
def t66795 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t66795_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,8,0,3,0,2] [9] [] t66795 = true := by
  decide +kernel
def t66794 : CertTree := (.conflictDup 4 6 9 11)
theorem t66794_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,0,3,9,2] [] [] t66794 = true := by
  decide +kernel
def t66793 : CertTree := (.branch false t104620 [(2,t104621),(6,t104622),(9,t104623)])
theorem t66793_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,9,3,0,2] [] [] t66793 = true := by
  dsimp only [t66793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104620_ok,t104621_ok,t104622_ok,t104623_ok]
  decide +kernel
def t66792 : CertTree := (.branch false t104616 [(2,t104617),(7,t104618),(9,t104619)])
theorem t66792_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,9,0,3,0,2] [] [] t66792 = true := by
  dsimp only [t66792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104616_ok,t104617_ok,t104618_ok,t104619_ok]
  decide +kernel
def t66791 : CertTree := (.conflictDup 0 3 3 5)
theorem t66791_ok : checkTreeNode 12 85 10 [1,5,9,8,7,4,0,0,3,0,2] [] [] t66791 = true := by
  decide +kernel
def t66790 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66790_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,0,3,0,2] [9] [] t66790 = true := by
  decide +kernel
def t66789 : CertTree := (.conflictDup 4 6 9 11)
theorem t66789_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,0,3,9,2] [] [] t66789 = true := by
  decide +kernel
def t66788 : CertTree := (.branch false t104612 [(3,t104613),(6,t104614),(9,t104615)])
theorem t66788_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,9,3,0,2] [] [] t66788 = true := by
  dsimp only [t66788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104612_ok,t104613_ok,t104614_ok,t104615_ok]
  decide +kernel
def t66787 : CertTree := (.conflictDup 1 3 5 7)
theorem t66787_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,9,0,3,0,2] [] [] t66787 = true := by
  decide +kernel
def t66786 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t66786_ok : checkTreeNode 12 85 10 [1,5,8,9,7,4,0,0,3,0,2] [] [] t66786 = true := by
  decide +kernel
def t66785 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t66785_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,0,3,0,2] [9] [] t66785 = true := by
  decide +kernel
def t66784 : CertTree := (.dual 10002 [(1667,p 0x1324e61a314824418820c2),(3333,p 0x294a)] [])
theorem t66784_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,9,3,8,2] [] [] t66784 = true := by
  decide +kernel
def t66783 : CertTree := (.conflictDup 5 7 8 11)
theorem t66783_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,0,3,8,2] [] [] t66783 = true := by
  decide +kernel
def t66782 : CertTree := (.conflictDup 4 6 8 11)
theorem t66782_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,0,3,8,2] [] [] t66782 = true := by
  decide +kernel
def t66781 : CertTree := (.dual 16 [(2,p 0x5d120e61e3148),(1,p 0x4cf1ce61a3148),(2,p 0x113c7398294a)] [])
theorem t66781_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,0,3,8,2] [] [] t66781 = true := by
  decide +kernel
def t66780 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t66780_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,0,3,8,2] [9] [] t66780 = true := by
  decide +kernel
def t66779 : CertTree := (.conflictDup 7 9 9 11)
theorem t66779_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,8,3,9,2] [] [] t66779 = true := by
  decide +kernel
def t66778 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t66778_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,8,3,0,2] [] [] t66778 = true := by
  decide +kernel
def t66777 : CertTree := (.branch false t104608 [(2,t104609),(6,t104610),(9,t104611)])
theorem t66777_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,8,3,0,2] [] [] t66777 = true := by
  dsimp only [t66777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104608_ok,t104609_ok,t104610_ok,t104611_ok]
  decide +kernel
def t66776 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66776_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,8,3,0,2] [] [] t66776 = true := by
  decide +kernel
def t66775 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t66775_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,8,3,0,2] [9] [] t66775 = true := by
  decide +kernel
def t66774 : CertTree := (.conflictDup 5 7 8 10)
theorem t66774_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,0,3,9,2] [] [] t66774 = true := by
  decide +kernel
def t66773 : CertTree := (.conflictDup 5 7 7 9)
theorem t66773_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,9,3,0,2] [] [] t66773 = true := by
  decide +kernel
def t66772 : CertTree := (.branch false t104604 [(2,t104605),(7,t104606),(9,t104607)])
theorem t66772_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,8,0,3,0,2] [] [] t66772 = true := by
  dsimp only [t66772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104604_ok,t104605_ok,t104606_ok,t104607_ok]
  decide +kernel
def t66771 : CertTree := (.branch false t104600 [(4,t104601),(7,t104602),(9,t104603)])
theorem t66771_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,8,0,3,0,2] [] [] t66771 = true := by
  dsimp only [t66771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104600_ok,t104601_ok,t104602_ok,t104603_ok]
  decide +kernel
def t66770 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t66770_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,0,3,0,2] [9] [] t66770 = true := by
  decide +kernel
def t66769 : CertTree := (.conflictDup 4 6 8 10)
theorem t66769_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,0,3,9,2] [] [] t66769 = true := by
  decide +kernel
def t66768 : CertTree := (.conflictDup 4 6 7 9)
theorem t66768_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,9,3,0,2] [] [] t66768 = true := by
  decide +kernel
def t66767 : CertTree := (.branch false t104596 [(2,t104597),(7,t104598),(9,t104599)])
theorem t66767_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,9,0,3,0,2] [] [] t66767 = true := by
  dsimp only [t66767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104596_ok,t104597_ok,t104598_ok,t104599_ok]
  decide +kernel
def t66766 : CertTree := (.conflictDup 0 3 3 5)
theorem t66766_ok : checkTreeNode 12 85 10 [1,5,9,7,8,4,0,0,3,0,2] [] [] t66766 = true := by
  decide +kernel
def t66765 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t66765_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,0,3,0,2] [9] [] t66765 = true := by
  decide +kernel
def t66764 : CertTree := (.conflictDup 7 9 9 11)
theorem t66764_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,8,3,9,2] [] [] t66764 = true := by
  decide +kernel
def t66763 : CertTree := (.conflictDup 0 3 5 7)
theorem t66763_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,9,8,3,0,2] [] [] t66763 = true := by
  decide +kernel
def t66762 : CertTree := (.conflictDup 0 3 4 6)
theorem t66762_ok : checkTreeNode 12 85 10 [1,5,7,0,9,4,0,8,3,0,2] [] [] t66762 = true := by
  decide +kernel
def t66761 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t66761_ok : checkTreeNode 12 85 10 [1,5,7,9,0,4,0,8,3,0,2] [] [] t66761 = true := by
  decide +kernel
def t66760 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t66760_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,8,3,0,2] [9] [] t66760 = true := by
  decide +kernel
def t35938 : CertTree := (.advance 8 10 t66841)
theorem t35938_ok : checkTreeNode 12 85 9 [1,0,5,7,0,4,0,0,3,6,2] [] [] t35938 = true := by
  dsimp only [t35938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66841_ok]
  decide +kernel
def t35937 : CertTree := (.branch false t66836 [(3,t66837),(4,t66838),(7,t66839),(9,t66840)])
theorem t35937_ok : checkTreeNode 12 85 9 [1,7,5,0,0,4,6,0,3,0,2] [] [] t35937 = true := by
  dsimp only [t35937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66836_ok,t66837_ok,t66838_ok,t66839_ok,t66840_ok]
  decide +kernel
def t35936 : CertTree := (.branch false t66831 [(3,t66832),(6,t66833),(7,t66834),(9,t66835)])
theorem t35936_ok : checkTreeNode 12 85 9 [1,7,5,0,6,4,0,0,3,0,2] [] [] t35936 = true := by
  dsimp only [t35936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66831_ok,t66832_ok,t66833_ok,t66834_ok,t66835_ok]
  decide +kernel
def t35935 : CertTree := (.conflictDup 1 3 8 10)
theorem t35935_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,0,3,8,2] [] [] t35935 = true := by
  decide +kernel
def t35934 : CertTree := (.conflictDup 1 3 7 9)
theorem t35934_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,8,3,0,2] [] [] t35934 = true := by
  decide +kernel
def t35933 : CertTree := (.conflictDup 0 3 5 7)
theorem t35933_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,8,0,3,0,2] [] [] t35933 = true := by
  decide +kernel
def t35932 : CertTree := (.conflictDup 0 3 4 6)
theorem t35932_ok : checkTreeNode 12 85 9 [1,6,5,0,8,4,0,0,3,0,2] [] [] t35932 = true := by
  decide +kernel
def t35931 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35931_ok : checkTreeNode 12 85 9 [1,6,5,8,0,4,0,0,3,0,2] [] [] t35931 = true := by
  decide +kernel
def t35930 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t35930_ok : checkTreeNode 12 85 9 [1,6,5,0,0,4,0,0,3,0,2] [8] [] t35930 = true := by
  decide +kernel
def t35929 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t35929_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,8,3,7,2] [] [] t35929 = true := by
  decide +kernel
def t35928 : CertTree := (.conflictDup 5 7 8 11)
theorem t35928_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,0,3,7,2] [] [] t35928 = true := by
  decide +kernel
def t35927 : CertTree := (.conflictDup 4 6 8 11)
theorem t35927_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,0,3,7,2] [] [] t35927 = true := by
  decide +kernel
def t35926 : CertTree := (.advance 9 11 t66830)
theorem t35926_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,0,3,7,2] [] [] t35926 = true := by
  dsimp only [t35926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66830_ok]
  decide +kernel
def t35925 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t35925_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,0,3,7,2] [] [] t35925 = true := by
  decide +kernel
def t35924 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t35924_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,0,3,7,2] [8] [] t35924 = true := by
  decide +kernel
def t35923 : CertTree := (.conflictDup 7 9 9 11)
theorem t35923_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,7,3,8,2] [] [] t35923 = true := by
  decide +kernel
def t35922 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35922_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,7,3,0,2] [] [] t35922 = true := by
  decide +kernel
def t35921 : CertTree := (.branch false t66825 [(2,t66826),(3,t66827),(6,t66828),(9,t66829)])
theorem t35921_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,7,3,0,2] [] [] t35921 = true := by
  dsimp only [t35921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66825_ok,t66826_ok,t66827_ok,t66828_ok,t66829_ok]
  decide +kernel
def t35920 : CertTree := (.branch false t66820 [(2,t66821),(4,t66822),(6,t66823),(9,t66824)])
theorem t35920_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,7,3,0,2] [] [] t35920 = true := by
  dsimp only [t35920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66820_ok,t66821_ok,t66822_ok,t66823_ok,t66824_ok]
  decide +kernel
def t35919 : CertTree := (.branch false t66815 [(3,t66816),(4,t66817),(6,t66818),(9,t66819)])
theorem t35919_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,7,3,0,2] [] [] t35919 = true := by
  dsimp only [t35919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66815_ok,t66816_ok,t66817_ok,t66818_ok,t66819_ok]
  decide +kernel
def t35918 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t35918_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,7,3,0,2] [8] [] t35918 = true := by
  decide +kernel
def t35917 : CertTree := (.conflictDup 5 7 8 10)
theorem t35917_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,0,3,8,2] [] [] t35917 = true := by
  decide +kernel
def t35916 : CertTree := (.conflictDup 5 7 7 9)
theorem t35916_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,8,3,0,2] [] [] t35916 = true := by
  decide +kernel
def t35915 : CertTree := (.branch false t66810 [(2,t66811),(3,t66812),(7,t66813),(9,t66814)])
theorem t35915_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,7,0,3,0,2] [] [] t35915 = true := by
  dsimp only [t35915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66810_ok,t66811_ok,t66812_ok,t66813_ok,t66814_ok]
  decide +kernel
def t35914 : CertTree := (.branch false t66805 [(2,t66806),(4,t66807),(7,t66808),(9,t66809)])
theorem t35914_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,7,0,3,0,2] [] [] t35914 = true := by
  dsimp only [t35914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66805_ok,t66806_ok,t66807_ok,t66808_ok,t66809_ok]
  decide +kernel
def t35913 : CertTree := (.branch false t66800 [(3,t66801),(4,t66802),(7,t66803),(9,t66804)])
theorem t35913_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,7,0,3,0,2] [] [] t35913 = true := by
  dsimp only [t35913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66800_ok,t66801_ok,t66802_ok,t66803_ok,t66804_ok]
  decide +kernel
def t35912 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t35912_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,0,3,0,2] [8] [] t35912 = true := by
  decide +kernel
def t35911 : CertTree := (.conflictDup 4 6 8 10)
theorem t35911_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,0,3,8,2] [] [] t35911 = true := by
  decide +kernel
def t35910 : CertTree := (.conflictDup 4 6 7 9)
theorem t35910_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,8,3,0,2] [] [] t35910 = true := by
  decide +kernel
def t35909 : CertTree := (.branch false t66795 [(2,t66796),(3,t66797),(7,t66798),(9,t66799)])
theorem t35909_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,8,0,3,0,2] [] [] t35909 = true := by
  dsimp only [t35909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66795_ok,t66796_ok,t66797_ok,t66798_ok,t66799_ok]
  decide +kernel
def t35908 : CertTree := (.branch false t66790 [(2,t66791),(6,t66792),(7,t66793),(9,t66794)])
theorem t35908_ok : checkTreeNode 12 85 9 [1,5,0,8,7,4,0,0,3,0,2] [] [] t35908 = true := by
  dsimp only [t35908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66790_ok,t66791_ok,t66792_ok,t66793_ok,t66794_ok]
  decide +kernel
def t35907 : CertTree := (.branch false t66785 [(3,t66786),(6,t66787),(7,t66788),(9,t66789)])
theorem t35907_ok : checkTreeNode 12 85 9 [1,5,8,0,7,4,0,0,3,0,2] [] [] t35907 = true := by
  dsimp only [t35907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66785_ok,t66786_ok,t66787_ok,t66788_ok,t66789_ok]
  decide +kernel
def t35906 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t35906_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,0,3,0,2] [8] [] t35906 = true := by
  decide +kernel
def t35905 : CertTree := (.branch false t66780 [(2,t66781),(4,t66782),(6,t66783),(7,t66784)])
theorem t35905_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,0,3,8,2] [] [] t35905 = true := by
  dsimp only [t35905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66780_ok,t66781_ok,t66782_ok,t66783_ok,t66784_ok]
  decide +kernel
def t35904 : CertTree := (.branch false t66775 [(2,t66776),(4,t66777),(6,t66778),(9,t66779)])
theorem t35904_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,8,3,0,2] [] [] t35904 = true := by
  dsimp only [t35904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66775_ok,t66776_ok,t66777_ok,t66778_ok,t66779_ok]
  decide +kernel
def t35903 : CertTree := (.branch false t66770 [(2,t66771),(4,t66772),(7,t66773),(9,t66774)])
theorem t35903_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,8,0,3,0,2] [] [] t35903 = true := by
  dsimp only [t35903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66770_ok,t66771_ok,t66772_ok,t66773_ok,t66774_ok]
  decide +kernel
def t35902 : CertTree := (.branch false t66765 [(2,t66766),(6,t66767),(7,t66768),(9,t66769)])
theorem t35902_ok : checkTreeNode 12 85 9 [1,5,0,7,8,4,0,0,3,0,2] [] [] t35902 = true := by
  dsimp only [t35902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66765_ok,t66766_ok,t66767_ok,t66768_ok,t66769_ok]
  decide +kernel
def t35901 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35901_ok : checkTreeNode 12 85 9 [1,5,8,7,0,4,0,0,3,0,2] [] [] t35901 = true := by
  decide +kernel
def t35900 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t35900_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,0,3,0,2] [8] [] t35900 = true := by
  decide +kernel
def t35899 : CertTree := (.conflictDup 0 3 8 11)
theorem t35899_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,0,3,8,2] [] [] t35899 = true := by
  decide +kernel
def t35898 : CertTree := (.branch false t66760 [(3,t66761),(4,t66762),(6,t66763),(9,t66764)])
theorem t35898_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,8,3,0,2] [] [] t35898 = true := by
  dsimp only [t35898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66760_ok,t66761_ok,t66762_ok,t66763_ok,t66764_ok]
  decide +kernel
def t35897 : CertTree := (.conflictDup 1 3 5 7)
theorem t35897_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,8,0,3,0,2] [] [] t35897 = true := by
  decide +kernel
def t35896 : CertTree := (.conflictDup 1 3 4 6)
theorem t35896_ok : checkTreeNode 12 85 9 [1,5,7,0,8,4,0,0,3,0,2] [] [] t35896 = true := by
  decide +kernel
def t35895 : CertTree := (.dual 10000 [(476,p 0x2e5a9255324e61e3148),(476,p 0x2e5a924d320e61a3148),(1429,p 0x2e5a924d11ce61a3148)] [])
theorem t35895_ok : checkTreeNode 12 85 9 [1,5,7,8,0,4,0,0,3,0,2] [] [] t35895 = true := by
  decide +kernel
def t35894 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t35894_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,0,3,0,2] [8] [] t35894 = true := by
  decide +kernel
def t18227 : CertTree := (.dual 10001 [(1667,p 0x2641cc34d10830e1882),(833,p 0x1e39cc34d10830e1882)] [])
theorem t18227_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,7,3,6,2] [] [] t18227 = true := by
  decide +kernel
def t18226 : CertTree := (.conflictDup 5 7 8 11)
theorem t18226_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,7,0,3,6,2] [] [] t18226 = true := by
  decide +kernel
def t18225 : CertTree := (.conflictDup 4 6 8 11)
theorem t18225_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,0,0,3,6,2] [] [] t18225 = true := by
  decide +kernel
def t18224 : CertTree := (.advance 9 11 t35938)
theorem t18224_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,0,0,3,6,2] [] [] t18224 = true := by
  dsimp only [t18224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35938_ok]
  decide +kernel
def t18223 : CertTree := (.conflictDup 0 2 9 11)
theorem t18223_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,0,0,3,6,2] [] [] t18223 = true := by
  decide +kernel
def t18222 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t18222_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,0,0,3,6,2] [7] [] t18222 = true := by
  decide +kernel
def t18221 : CertTree := (.conflictDup 5 7 8 10)
theorem t18221_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,6,0,3,7,2] [] [] t18221 = true := by
  decide +kernel
def t18220 : CertTree := (.conflictDup 5 7 7 9)
theorem t18220_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,6,7,3,0,2] [] [] t18220 = true := by
  decide +kernel
def t18219 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18219_ok : checkTreeNode 12 85 8 [1,0,5,0,7,4,6,0,3,0,2] [] [] t18219 = true := by
  decide +kernel
def t18218 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t18218_ok : checkTreeNode 12 85 8 [1,0,5,7,0,4,6,0,3,0,2] [] [] t18218 = true := by
  decide +kernel
def t18217 : CertTree := (.advance 0 2 t35937)
theorem t18217_ok : checkTreeNode 12 85 8 [1,7,5,0,0,4,6,0,3,0,2] [] [] t18217 = true := by
  dsimp only [t18217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35937_ok]
  decide +kernel
def t18216 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t18216_ok : checkTreeNode 12 85 8 [1,0,5,0,0,4,6,0,3,0,2] [7] [] t18216 = true := by
  decide +kernel
def t18215 : CertTree := (.conflictDup 4 6 8 10)
theorem t18215_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,0,3,7,2] [] [] t18215 = true := by
  decide +kernel
def t18214 : CertTree := (.conflictDup 4 6 7 9)
theorem t18214_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,7,3,0,2] [] [] t18214 = true := by
  decide +kernel
def t18213 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18213_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,7,0,3,0,2] [] [] t18213 = true := by
  decide +kernel
def t18212 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t18212_ok : checkTreeNode 12 85 8 [1,0,5,7,6,4,0,0,3,0,2] [] [] t18212 = true := by
  decide +kernel
def t18211 : CertTree := (.advance 0 2 t35936)
theorem t18211_ok : checkTreeNode 12 85 8 [1,7,5,0,6,4,0,0,3,0,2] [] [] t18211 = true := by
  dsimp only [t18211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35936_ok]
  decide +kernel
def t18210 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t18210_ok : checkTreeNode 12 85 8 [1,0,5,0,6,4,0,0,3,0,2] [7] [] t18210 = true := by
  decide +kernel
def t18209 : CertTree := (.dual 10003 [(1429,p 0x5d320e61e314818a3122082),(714,p 0xf1ce60a1082)] [])
theorem t18209_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,0,0,3,7,2] [] [] t18209 = true := by
  decide +kernel
def t18208 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t18208_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,0,7,3,0,2] [] [] t18208 = true := by
  decide +kernel
def t18207 : CertTree := (.conflictDup 2 4 5 7)
theorem t18207_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,7,0,3,0,2] [] [] t18207 = true := by
  decide +kernel
def t18206 : CertTree := (.conflictDup 2 4 4 6)
theorem t18206_ok : checkTreeNode 12 85 8 [1,0,5,6,7,4,0,0,3,0,2] [] [] t18206 = true := by
  decide +kernel
def t18205 : CertTree := (.dual 10002 [(556,p 0x172d492e992730f18a40c51852882942),(1111,p 0x2e5a924d31ce61a2948),(555,p 0x2e5a924511ce61a2948)] [])
theorem t18205_ok : checkTreeNode 12 85 8 [1,7,5,6,0,4,0,0,3,0,2] [] [] t18205 = true := by
  decide +kernel
def t18204 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394818a3162882),(1,p 0x2e5a925d320e61e314814a3122082),(2,p 0x172d492e890730f18a4122082),(3,p 0x172d492288e730d14a40e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t18204_ok : checkTreeNode 12 85 8 [1,0,5,6,0,4,0,0,3,0,2] [7] [] t18204 = true := by
  decide +kernel
def t18203 : CertTree := (.branch false t35930 [(3,t35931),(4,t35932),(6,t35933),(7,t35934),(9,t35935)])
theorem t18203_ok : checkTreeNode 12 85 8 [1,6,5,0,0,4,0,0,3,0,2] [] [] t18203 = true := by
  dsimp only [t18203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35930_ok,t35931_ok,t35932_ok,t35933_ok,t35934_ok,t35935_ok]
  decide +kernel
def t18202 : CertTree := (.branch false t35924 [(2,t35925),(3,t35926),(4,t35927),(6,t35928),(7,t35929)])
theorem t18202_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,0,3,7,2] [] [] t18202 = true := by
  dsimp only [t18202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35924_ok,t35925_ok,t35926_ok,t35927_ok,t35928_ok,t35929_ok]
  decide +kernel
def t18201 : CertTree := (.branch false t35918 [(2,t35919),(3,t35920),(4,t35921),(6,t35922),(9,t35923)])
theorem t18201_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,7,3,0,2] [] [] t18201 = true := by
  dsimp only [t18201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35918_ok,t35919_ok,t35920_ok,t35921_ok,t35922_ok,t35923_ok]
  decide +kernel
def t18200 : CertTree := (.branch false t35912 [(2,t35913),(3,t35914),(4,t35915),(7,t35916),(9,t35917)])
theorem t18200_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,7,0,3,0,2] [] [] t18200 = true := by
  dsimp only [t18200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35912_ok,t35913_ok,t35914_ok,t35915_ok,t35916_ok,t35917_ok]
  decide +kernel
def t18199 : CertTree := (.branch false t35906 [(2,t35907),(3,t35908),(6,t35909),(7,t35910),(9,t35911)])
theorem t18199_ok : checkTreeNode 12 85 8 [1,5,0,0,7,4,0,0,3,0,2] [] [] t18199 = true := by
  dsimp only [t18199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35906_ok,t35907_ok,t35908_ok,t35909_ok,t35910_ok,t35911_ok]
  decide +kernel
def t18198 : CertTree := (.branch false t35900 [(2,t35901),(4,t35902),(6,t35903),(7,t35904),(9,t35905)])
theorem t18198_ok : checkTreeNode 12 85 8 [1,5,0,7,0,4,0,0,3,0,2] [] [] t18198 = true := by
  dsimp only [t18198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35900_ok,t35901_ok,t35902_ok,t35903_ok,t35904_ok,t35905_ok]
  decide +kernel
def t18197 : CertTree := (.branch false t35894 [(3,t35895),(4,t35896),(6,t35897),(7,t35898),(9,t35899)])
theorem t18197_ok : checkTreeNode 12 85 8 [1,5,7,0,0,4,0,0,3,0,2] [] [] t18197 = true := by
  dsimp only [t18197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35894_ok,t35895_ok,t35896_ok,t35897_ok,t35898_ok,t35899_ok]
  decide +kernel
def t18196 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t18196_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,0,3,0,2] [7] [] t18196 = true := by
  decide +kernel
def t8532 : CertTree := (.branch false t18222 [(1,t18223),(3,t18224),(4,t18225),(6,t18226),(7,t18227)])
theorem t8532_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,0,3,6,2] [] [] t8532 = true := by
  dsimp only [t8532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18222_ok,t18223_ok,t18224_ok,t18225_ok,t18226_ok,t18227_ok]
  decide +kernel
def t8531 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8531_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,6,3,0,2] [] [] t8531 = true := by
  decide +kernel
def t8530 : CertTree := (.branch false t18216 [(1,t18217),(3,t18218),(4,t18219),(7,t18220),(9,t18221)])
theorem t8530_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,6,0,3,0,2] [] [] t8530 = true := by
  dsimp only [t8530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18216_ok,t18217_ok,t18218_ok,t18219_ok,t18220_ok,t18221_ok]
  decide +kernel
def t8529 : CertTree := (.branch false t18210 [(1,t18211),(3,t18212),(6,t18213),(7,t18214),(9,t18215)])
theorem t8529_ok : checkTreeNode 12 85 7 [1,0,5,0,6,4,0,0,3,0,2] [] [] t8529 = true := by
  dsimp only [t8529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18210_ok,t18211_ok,t18212_ok,t18213_ok,t18214_ok,t18215_ok]
  decide +kernel
def t8528 : CertTree := (.branch false t18204 [(1,t18205),(4,t18206),(6,t18207),(7,t18208),(9,t18209)])
theorem t8528_ok : checkTreeNode 12 85 7 [1,0,5,6,0,4,0,0,3,0,2] [] [] t8528 = true := by
  dsimp only [t8528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18204_ok,t18205_ok,t18206_ok,t18207_ok,t18208_ok,t18209_ok]
  decide +kernel
def t8527 : CertTree := (.advance 0 2 t18203)
theorem t8527_ok : checkTreeNode 12 85 7 [1,6,5,0,0,4,0,0,3,0,2] [] [] t8527 = true := by
  dsimp only [t8527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18203_ok]
  decide +kernel
def t8526 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f1883162882),(1,p 0x5cb524ba641cc3cd1483122082),(2,p 0x5cb524ba241cc3cd1083122082),(3,p 0x172d492288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t8526_ok : checkTreeNode 12 85 7 [1,0,5,0,0,4,0,0,3,0,2] [6] [] t8526 = true := by
  decide +kernel
def t8525 : CertTree := (.branch false t18196 [(2,t18197),(3,t18198),(4,t18199),(6,t18200),(7,t18201),(9,t18202)])
theorem t8525_ok : checkTreeNode 12 85 7 [1,5,0,0,0,4,0,0,3,0,2] [] [] t8525 = true := by
  dsimp only [t8525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18196_ok,t18197_ok,t18198_ok,t18199_ok,t18200_ok,t18201_ok,t18202_ok]
  decide +kernel
def t3208 : CertTree := (.branch false t8526 [(1,t8527),(3,t8528),(4,t8529),(6,t8530),(7,t8531),(9,t8532)])
theorem t3208_ok : checkTreeNode 12 85 6 [1,0,5,0,0,4,0,0,3,0,2] [] [] t3208 = true := by
  dsimp only [t3208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8526_ok,t8527_ok,t8528_ok,t8529_ok,t8530_ok,t8531_ok,t8532_ok]
  decide +kernel
def t3207 : CertTree := (.advance 0 2 t8525)
theorem t3207_ok : checkTreeNode 12 85 6 [1,5,0,0,0,4,0,0,3,0,2] [] [] t3207 = true := by
  dsimp only [t3207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8525_ok]
  decide +kernel
end Pure12L85
