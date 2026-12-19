import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230296 : CertTree := (.conflictDup 3 5 7 10)
theorem t230296_ok : checkTreeNode 11 72 18 [6,2,5,17,1,9,12,4,11,3] [] [] t230296 = true := by
  decide +kernel
def t230295 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230295_ok : checkTreeNode 11 72 18 [6,2,5,0,1,9,12,4,11,3] [17] [] t230295 = true := by
  decide +kernel
def t230294 : CertTree := (.conflictDup 3 5 7 10)
theorem t230294_ok : checkTreeNode 11 72 18 [5,2,6,17,1,9,12,4,11,3] [] [] t230294 = true := by
  decide +kernel
def t230293 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230293_ok : checkTreeNode 11 72 18 [5,2,6,0,1,9,12,4,11,3] [17] [] t230293 = true := by
  decide +kernel
def t229782 : CertTree := (.conflictDup 1 3 6 8)
theorem t229782_ok : checkTreeNode 11 72 17 [6,2,16,11,1,9,5,13,4,3] [] [] t229782 = true := by
  decide +kernel
def t229781 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229781_ok : checkTreeNode 11 72 17 [6,2,0,11,1,9,5,13,4,3] [16] [] t229781 = true := by
  decide +kernel
def t229780 : CertTree := (.branch false t230295 [(3,t230296)])
theorem t229780_ok : checkTreeNode 11 72 17 [6,2,5,0,1,9,12,4,11,3] [] [] t229780 = true := by
  dsimp only [t229780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230295_ok,t230296_ok]
  decide +kernel
def t229779 : CertTree := (.branch false t230293 [(3,t230294)])
theorem t229779_ok : checkTreeNode 11 72 17 [5,2,6,0,1,9,12,4,11,3] [] [] t229779 = true := by
  dsimp only [t229779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230293_ok,t230294_ok]
  decide +kernel
def t228371 : CertTree := (.branch false t229781 [(2,t229782)])
theorem t228371_ok : checkTreeNode 11 72 16 [6,2,0,11,1,9,5,13,4,3] [] [] t228371 = true := by
  dsimp only [t228371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229781_ok,t229782_ok]
  decide +kernel
def t228370 : CertTree := (.advance 6 8 t229780)
theorem t228370_ok : checkTreeNode 11 72 16 [6,2,5,0,1,9,12,4,11,3] [] [] t228370 = true := by
  dsimp only [t228370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229780_ok]
  decide +kernel
def t228369 : CertTree := (.advance 6 8 t229779)
theorem t228369_ok : checkTreeNode 11 72 16 [5,2,6,0,1,9,12,4,11,3] [] [] t228369 = true := by
  dsimp only [t228369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229779_ok]
  decide +kernel
def t225537 : CertTree := (.advance 4 7 t228371)
theorem t225537_ok : checkTreeNode 11 72 15 [6,2,0,11,1,9,5,13,4,3] [] [] t225537 = true := by
  dsimp only [t225537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228371_ok]
  decide +kernel
def t225536 : CertTree := (.advance 7 9 t228370)
theorem t225536_ok : checkTreeNode 11 72 15 [6,2,5,0,1,9,12,4,11,3] [] [] t225536 = true := by
  dsimp only [t225536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228370_ok]
  decide +kernel
def t225535 : CertTree := (.advance 7 9 t228369)
theorem t225535_ok : checkTreeNode 11 72 15 [5,2,6,0,1,9,12,4,11,3] [] [] t225535 = true := by
  dsimp only [t225535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228369_ok]
  decide +kernel
def t219721 : CertTree := (.conflictDup 5 7 7 9)
theorem t219721_ok : checkTreeNode 11 72 14 [3,6,2,0,1,13,4,10,7,5] [] [] t219721 = true := by
  decide +kernel
def t219720 : CertTree := (.conflictDup 1 5 7 10)
theorem t219720_ok : checkTreeNode 11 72 14 [3,6,2,13,1,0,4,10,7,5] [] [] t219720 = true := by
  decide +kernel
def t219719 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t219719_ok : checkTreeNode 11 72 14 [3,6,2,0,1,0,4,10,7,5] [13] [] t219719 = true := by
  decide +kernel
def t219718 : CertTree := (.advance 5 7 t225537)
theorem t219718_ok : checkTreeNode 11 72 14 [6,2,0,11,1,9,5,13,4,3] [] [] t219718 = true := by
  dsimp only [t219718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225537_ok]
  decide +kernel
def t219717 : CertTree := (.conflictDup 1 3 4 7)
theorem t219717_ok : checkTreeNode 11 72 14 [6,2,13,11,1,9,5,0,4,3] [] [] t219717 = true := by
  decide +kernel
def t219716 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219716_ok : checkTreeNode 11 72 14 [6,2,0,11,1,9,5,0,4,3] [13] [] t219716 = true := by
  decide +kernel
def t219715 : CertTree := (.conflictDup 4 7 7 9)
theorem t219715_ok : checkTreeNode 11 72 14 [6,2,0,9,1,11,5,13,4,3] [] [] t219715 = true := by
  decide +kernel
def t219714 : CertTree := (.conflictDup 0 3 3 6)
theorem t219714_ok : checkTreeNode 11 72 14 [6,2,13,9,1,11,5,0,4,3] [] [] t219714 = true := by
  decide +kernel
def t219713 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219713_ok : checkTreeNode 11 72 14 [6,2,0,9,1,11,5,0,4,3] [13] [] t219713 = true := by
  decide +kernel
def t219712 : CertTree := (.advance 8 10 t225536)
theorem t219712_ok : checkTreeNode 11 72 14 [6,2,5,0,1,9,12,4,11,3] [] [] t219712 = true := by
  dsimp only [t219712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225536_ok]
  decide +kernel
def t219711 : CertTree := (.advance 8 10 t225535)
theorem t219711_ok : checkTreeNode 11 72 14 [5,2,6,0,1,9,12,4,11,3] [] [] t219711 = true := by
  dsimp only [t219711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225535_ok]
  decide +kernel
def t206651 : CertTree := (.branch false t219719 [(3,t219720),(5,t219721)])
theorem t206651_ok : checkTreeNode 11 72 13 [3,6,2,0,1,0,4,10,7,5] [] [] t206651 = true := by
  dsimp only [t206651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219719_ok,t219720_ok,t219721_ok]
  decide +kernel
def t206650 : CertTree := (.conflictDup 4 6 7 9)
theorem t206650_ok : checkTreeNode 11 72 13 [6,2,0,10,1,12,5,9,4,3] [] [] t206650 = true := by
  decide +kernel
def t206649 : CertTree := (.conflictDup 1 3 6 8)
theorem t206649_ok : checkTreeNode 11 72 13 [6,2,12,10,1,0,5,9,4,3] [] [] t206649 = true := by
  decide +kernel
def t206648 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206648_ok : checkTreeNode 11 72 13 [6,2,0,10,1,0,5,9,4,3] [12] [] t206648 = true := by
  decide +kernel
def t206647 : CertTree := (.branch false t219716 [(2,t219717),(7,t219718)])
theorem t206647_ok : checkTreeNode 11 72 13 [6,2,0,11,1,9,5,0,4,3] [] [] t206647 = true := by
  dsimp only [t206647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219716_ok,t219717_ok,t219718_ok]
  decide +kernel
def t206646 : CertTree := (.conflictDup 0 3 7 10)
theorem t206646_ok : checkTreeNode 11 72 13 [6,2,11,0,1,9,5,12,4,3] [] [] t206646 = true := by
  decide +kernel
def t206645 : CertTree := (.conflictDup 1 3 3 5)
theorem t206645_ok : checkTreeNode 11 72 13 [6,2,11,12,1,9,5,0,4,3] [] [] t206645 = true := by
  decide +kernel
def t206644 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206644_ok : checkTreeNode 11 72 13 [6,2,11,0,1,9,5,0,4,3] [12] [] t206644 = true := by
  decide +kernel
def t206643 : CertTree := (.conflictDup 4 7 7 10)
theorem t206643_ok : checkTreeNode 11 72 13 [6,2,0,9,1,12,5,11,4,3] [] [] t206643 = true := by
  decide +kernel
def t206642 : CertTree := (.conflictDup 1 4 6 10)
theorem t206642_ok : checkTreeNode 11 72 13 [6,2,12,9,1,0,5,11,4,3] [] [] t206642 = true := by
  decide +kernel
def t206641 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206641_ok : checkTreeNode 11 72 13 [6,2,0,9,1,0,5,11,4,3] [12] [] t206641 = true := by
  decide +kernel
def t206640 : CertTree := (.branch false t219713 [(2,t219714),(7,t219715)])
theorem t206640_ok : checkTreeNode 11 72 13 [6,2,0,9,1,11,5,0,4,3] [] [] t206640 = true := by
  dsimp only [t206640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219713_ok,t219714_ok,t219715_ok]
  decide +kernel
def t206639 : CertTree := (.advance 0 3 t219712)
theorem t206639_ok : checkTreeNode 11 72 13 [6,2,5,0,1,9,12,4,11,3] [] [] t206639 = true := by
  dsimp only [t206639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219712_ok]
  decide +kernel
def t206638 : CertTree := (.conflictDup 2 5 7 10)
theorem t206638_ok : checkTreeNode 11 72 13 [6,2,5,12,1,9,0,4,11,3] [] [] t206638 = true := by
  decide +kernel
def t206637 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206637_ok : checkTreeNode 11 72 13 [6,2,5,0,1,9,0,4,11,3] [12] [] t206637 = true := by
  decide +kernel
def t206636 : CertTree := (.conflictDup 6 8 8 10)
theorem t206636_ok : checkTreeNode 11 72 13 [6,2,5,0,1,9,11,4,12,3] [] [] t206636 = true := by
  decide +kernel
def t206635 : CertTree := (.conflictDup 1 5 5 7)
theorem t206635_ok : checkTreeNode 11 72 13 [6,2,5,12,1,9,11,4,0,3] [] [] t206635 = true := by
  decide +kernel
def t206634 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206634_ok : checkTreeNode 11 72 13 [6,2,5,0,1,9,11,4,0,3] [12] [] t206634 = true := by
  decide +kernel
def t206633 : CertTree := (.advance 0 3 t219711)
theorem t206633_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,12,4,11,3] [] [] t206633 = true := by
  dsimp only [t206633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219711_ok]
  decide +kernel
def t206632 : CertTree := (.conflictDup 2 4 7 10)
theorem t206632_ok : checkTreeNode 11 72 13 [5,2,6,12,1,9,0,4,11,3] [] [] t206632 = true := by
  decide +kernel
def t206631 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206631_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,0,4,11,3] [12] [] t206631 = true := by
  decide +kernel
def t206630 : CertTree := (.conflictDup 6 8 8 10)
theorem t206630_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,11,4,12,3] [] [] t206630 = true := by
  decide +kernel
def t206629 : CertTree := (.conflictDup 1 4 5 7)
theorem t206629_ok : checkTreeNode 11 72 13 [5,2,6,12,1,9,11,4,0,3] [] [] t206629 = true := by
  decide +kernel
def t206628 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206628_ok : checkTreeNode 11 72 13 [5,2,6,0,1,9,11,4,0,3] [12] [] t206628 = true := by
  decide +kernel
def t181997 : CertTree := (.advance 8 10 t206651)
theorem t181997_ok : checkTreeNode 11 72 12 [3,6,2,0,1,0,4,10,7,5] [] [] t181997 = true := by
  dsimp only [t181997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206651_ok]
  decide +kernel
def t181996 : CertTree := (.branch false t206648 [(2,t206649),(5,t206650)])
theorem t181996_ok : checkTreeNode 11 72 12 [6,2,0,10,1,0,5,9,4,3] [] [] t181996 = true := by
  dsimp only [t181996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206648_ok,t206649_ok,t206650_ok]
  decide +kernel
def t181995 : CertTree := (.conflictDup 4 7 7 9)
theorem t181995_ok : checkTreeNode 11 72 12 [6,2,0,0,1,9,5,11,4,3] [] [] t181995 = true := by
  decide +kernel
def t181994 : CertTree := (.advance 3 5 t206647)
theorem t181994_ok : checkTreeNode 11 72 12 [6,2,0,11,1,9,5,0,4,3] [] [] t181994 = true := by
  dsimp only [t181994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206647_ok]
  decide +kernel
def t181993 : CertTree := (.branch false t206644 [(3,t206645),(7,t206646)])
theorem t181993_ok : checkTreeNode 11 72 12 [6,2,11,0,1,9,5,0,4,3] [] [] t181993 = true := by
  dsimp only [t181993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206644_ok,t206645_ok,t206646_ok]
  decide +kernel
def t181992 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t181992_ok : checkTreeNode 11 72 12 [6,2,0,0,1,9,5,0,4,3] [11] [] t181992 = true := by
  decide +kernel
def t181991 : CertTree := (.branch false t206641 [(2,t206642),(5,t206643)])
theorem t181991_ok : checkTreeNode 11 72 12 [6,2,0,9,1,0,5,11,4,3] [] [] t181991 = true := by
  dsimp only [t181991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206641_ok,t206642_ok,t206643_ok]
  decide +kernel
def t181990 : CertTree := (.advance 4 6 t206640)
theorem t181990_ok : checkTreeNode 11 72 12 [6,2,0,9,1,11,5,0,4,3] [] [] t181990 = true := by
  dsimp only [t181990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206640_ok]
  decide +kernel
def t181989 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t181989_ok : checkTreeNode 11 72 12 [6,2,11,9,1,0,5,0,4,3] [] [] t181989 = true := by
  decide +kernel
def t181988 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t181988_ok : checkTreeNode 11 72 12 [6,2,0,9,1,0,5,0,4,3] [11] [] t181988 = true := by
  decide +kernel
def t181987 : CertTree := (.branch false t206637 [(3,t206638),(6,t206639)])
theorem t181987_ok : checkTreeNode 11 72 12 [6,2,5,0,1,9,0,4,11,3] [] [] t181987 = true := by
  dsimp only [t181987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206637_ok,t206638_ok,t206639_ok]
  decide +kernel
def t181986 : CertTree := (.branch false t206634 [(3,t206635),(8,t206636)])
theorem t181986_ok : checkTreeNode 11 72 12 [6,2,5,0,1,9,11,4,0,3] [] [] t181986 = true := by
  dsimp only [t181986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206634_ok,t206635_ok,t206636_ok]
  decide +kernel
def t181985 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t181985_ok : checkTreeNode 11 72 12 [6,2,5,11,1,9,0,4,0,3] [] [] t181985 = true := by
  decide +kernel
def t181984 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t181984_ok : checkTreeNode 11 72 12 [6,2,5,0,1,9,0,4,0,3] [11] [] t181984 = true := by
  decide +kernel
def t181983 : CertTree := (.branch false t206631 [(3,t206632),(6,t206633)])
theorem t181983_ok : checkTreeNode 11 72 12 [5,2,6,0,1,9,0,4,11,3] [] [] t181983 = true := by
  dsimp only [t181983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206631_ok,t206632_ok,t206633_ok]
  decide +kernel
def t181982 : CertTree := (.branch false t206628 [(3,t206629),(8,t206630)])
theorem t181982_ok : checkTreeNode 11 72 12 [5,2,6,0,1,9,11,4,0,3] [] [] t181982 = true := by
  dsimp only [t181982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206628_ok,t206629_ok,t206630_ok]
  decide +kernel
def t181981 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t181981_ok : checkTreeNode 11 72 12 [5,2,6,11,1,9,0,4,0,3] [] [] t181981 = true := by
  decide +kernel
def t181980 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t181980_ok : checkTreeNode 11 72 12 [5,2,6,0,1,9,0,4,0,3] [11] [] t181980 = true := by
  decide +kernel
def t148680 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148680_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,10,4,5,6] [] [] t148680 = true := by
  decide +kernel
def t148679 : CertTree := (.conflictDup 3 5 8 10)
theorem t148679_ok : checkTreeNode 11 72 11 [3,0,2,10,1,7,0,4,5,6] [] [] t148679 = true := by
  decide +kernel
def t148678 : CertTree := (.conflictDup 0 3 7 10)
theorem t148678_ok : checkTreeNode 11 72 11 [3,10,2,0,1,7,0,4,5,6] [] [] t148678 = true := by
  decide +kernel
def t148677 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148677_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,0,4,5,6] [10] [] t148677 = true := by
  decide +kernel
def t148676 : CertTree := (.advance 0 3 t181997)
theorem t148676_ok : checkTreeNode 11 72 11 [3,6,2,0,1,0,4,10,7,5] [] [] t148676 = true := by
  dsimp only [t148676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181997_ok]
  decide +kernel
def t148675 : CertTree := (.conflictDup 0 3 4 6)
theorem t148675_ok : checkTreeNode 11 72 11 [3,6,2,0,1,10,4,0,7,5] [] [] t148675 = true := by
  decide +kernel
def t148674 : CertTree := (.conflictDup 2 4 8 10)
theorem t148674_ok : checkTreeNode 11 72 11 [3,6,2,10,1,0,4,0,7,5] [] [] t148674 = true := by
  decide +kernel
def t148673 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148673_ok : checkTreeNode 11 72 11 [3,6,2,0,1,0,4,0,7,5] [10] [] t148673 = true := by
  decide +kernel
def t148672 : CertTree := (.conflictDup 4 7 7 10)
theorem t148672_ok : checkTreeNode 11 72 11 [6,2,0,0,1,10,5,9,4,3] [] [] t148672 = true := by
  decide +kernel
def t148671 : CertTree := (.advance 3 5 t181996)
theorem t148671_ok : checkTreeNode 11 72 11 [6,2,0,10,1,0,5,9,4,3] [] [] t148671 = true := by
  dsimp only [t148671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181996_ok]
  decide +kernel
def t148670 : CertTree := (.conflictDup 0 3 6 9)
theorem t148670_ok : checkTreeNode 11 72 11 [6,2,10,0,1,0,5,9,4,3] [] [] t148670 = true := by
  decide +kernel
def t148669 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t148669_ok : checkTreeNode 11 72 11 [6,2,0,0,1,0,5,9,4,3] [10] [] t148669 = true := by
  decide +kernel
def t148668 : CertTree := (.branch false t181992 [(2,t181993),(3,t181994),(7,t181995)])
theorem t148668_ok : checkTreeNode 11 72 11 [6,2,0,0,1,9,5,0,4,3] [] [] t148668 = true := by
  dsimp only [t148668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181992_ok,t181993_ok,t181994_ok,t181995_ok]
  decide +kernel
def t148667 : CertTree := (.branch false t181988 [(2,t181989),(5,t181990),(7,t181991)])
theorem t148667_ok : checkTreeNode 11 72 11 [6,2,0,9,1,0,5,0,4,3] [] [] t148667 = true := by
  dsimp only [t148667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181988_ok,t181989_ok,t181990_ok,t181991_ok]
  decide +kernel
def t148666 : CertTree := (.conflictDup 0 3 7 10)
theorem t148666_ok : checkTreeNode 11 72 11 [6,2,9,0,1,0,5,10,4,3] [] [] t148666 = true := by
  decide +kernel
def t148665 : CertTree := (.conflictDup 1 3 4 6)
theorem t148665_ok : checkTreeNode 11 72 11 [6,2,9,0,1,10,5,0,4,3] [] [] t148665 = true := by
  decide +kernel
def t148664 : CertTree := (.conflictDup 1 3 3 5)
theorem t148664_ok : checkTreeNode 11 72 11 [6,2,9,10,1,0,5,0,4,3] [] [] t148664 = true := by
  decide +kernel
def t148663 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148663_ok : checkTreeNode 11 72 11 [6,2,9,0,1,0,5,0,4,3] [10] [] t148663 = true := by
  decide +kernel
def t148662 : CertTree := (.branch false t181984 [(3,t181985),(6,t181986),(8,t181987)])
theorem t148662_ok : checkTreeNode 11 72 11 [6,2,5,0,1,9,0,4,0,3] [] [] t148662 = true := by
  dsimp only [t148662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181984_ok,t181985_ok,t181986_ok,t181987_ok]
  decide +kernel
def t148661 : CertTree := (.branch false t181980 [(3,t181981),(6,t181982),(8,t181983)])
theorem t148661_ok : checkTreeNode 11 72 11 [5,2,6,0,1,9,0,4,0,3] [] [] t148661 = true := by
  dsimp only [t148661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181980_ok,t181981_ok,t181982_ok,t181983_ok]
  decide +kernel
def t109342 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t109342_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,9,4,6,5] [] [] t109342 = true := by
  decide +kernel
def t109341 : CertTree := (.conflictDup 2 4 8 10)
theorem t109341_ok : checkTreeNode 11 72 10 [3,0,2,9,1,7,0,4,6,5] [] [] t109341 = true := by
  decide +kernel
def t109340 : CertTree := (.conflictDup 1 3 8 10)
theorem t109340_ok : checkTreeNode 11 72 10 [3,9,2,0,1,7,0,4,6,5] [] [] t109340 = true := by
  decide +kernel
def t109339 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109339_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,0,4,6,5] [9] [] t109339 = true := by
  decide +kernel
def t109338 : CertTree := (.conflictDup 6 8 8 10)
theorem t109338_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,9,4,8,5] [] [] t109338 = true := by
  decide +kernel
def t109337 : CertTree := (.conflictDup 2 5 7 9)
theorem t109337_ok : checkTreeNode 11 72 10 [3,0,2,9,1,6,0,4,8,5] [] [] t109337 = true := by
  decide +kernel
def t109336 : CertTree := (.conflictDup 0 2 7 9)
theorem t109336_ok : checkTreeNode 11 72 10 [3,9,2,0,1,6,0,4,8,5] [] [] t109336 = true := by
  decide +kernel
def t109335 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109335_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,0,4,8,5] [9] [] t109335 = true := by
  decide +kernel
def t109334 : CertTree := (.conflictDup 0 3 7 9)
theorem t109334_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,0,4,9,5] [] [] t109334 = true := by
  decide +kernel
def t109333 : CertTree := (.conflictDup 0 3 6 8)
theorem t109333_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,9,4,0,5] [] [] t109333 = true := by
  decide +kernel
def t109332 : CertTree := (.conflictDup 1 3 3 5)
theorem t109332_ok : checkTreeNode 11 72 10 [3,8,2,9,1,6,0,4,0,5] [] [] t109332 = true := by
  decide +kernel
def t109331 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109331_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,0,4,0,5] [9] [] t109331 = true := by
  decide +kernel
def t109330 : CertTree := (.branch false t148677 [(1,t148678),(3,t148679),(6,t148680)])
theorem t109330_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,0,4,5,6] [] [] t109330 = true := by
  dsimp only [t109330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148677_ok,t148678_ok,t148679_ok,t148680_ok]
  decide +kernel
def t109329 : CertTree := (.branch false t148673 [(3,t148674),(5,t148675),(7,t148676)])
theorem t109329_ok : checkTreeNode 11 72 10 [3,6,2,0,1,0,4,0,7,5] [] [] t109329 = true := by
  dsimp only [t109329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148673_ok,t148674_ok,t148675_ok,t148676_ok]
  decide +kernel
def t109328 : CertTree := (.branch false t148669 [(2,t148670),(3,t148671),(5,t148672)])
theorem t109328_ok : checkTreeNode 11 72 10 [6,2,0,0,1,0,5,9,4,3] [] [] t109328 = true := by
  dsimp only [t109328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148669_ok,t148670_ok,t148671_ok,t148672_ok]
  decide +kernel
def t109327 : CertTree := (.advance 4 6 t148668)
theorem t109327_ok : checkTreeNode 11 72 10 [6,2,0,0,1,9,5,0,4,3] [] [] t109327 = true := by
  dsimp only [t109327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148668_ok]
  decide +kernel
def t109326 : CertTree := (.advance 3 5 t148667)
theorem t109326_ok : checkTreeNode 11 72 10 [6,2,0,9,1,0,5,0,4,3] [] [] t109326 = true := by
  dsimp only [t109326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148667_ok]
  decide +kernel
def t109325 : CertTree := (.branch false t148663 [(3,t148664),(5,t148665),(7,t148666)])
theorem t109325_ok : checkTreeNode 11 72 10 [6,2,9,0,1,0,5,0,4,3] [] [] t109325 = true := by
  dsimp only [t109325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148663_ok,t148664_ok,t148665_ok,t148666_ok]
  decide +kernel
def t109324 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109324_ok : checkTreeNode 11 72 10 [6,2,0,0,1,0,5,0,4,3] [9] [] t109324 = true := by
  decide +kernel
def t109323 : CertTree := (.conflictDup 0 3 7 9)
theorem t109323_ok : checkTreeNode 11 72 10 [6,2,5,0,1,0,0,4,9,3] [] [] t109323 = true := by
  decide +kernel
def t109322 : CertTree := (.conflictDup 0 3 6 8)
theorem t109322_ok : checkTreeNode 11 72 10 [6,2,5,0,1,0,9,4,0,3] [] [] t109322 = true := by
  decide +kernel
def t109321 : CertTree := (.advance 4 6 t148662)
theorem t109321_ok : checkTreeNode 11 72 10 [6,2,5,0,1,9,0,4,0,3] [] [] t109321 = true := by
  dsimp only [t109321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148662_ok]
  decide +kernel
def t109320 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109320_ok : checkTreeNode 11 72 10 [6,2,5,9,1,0,0,4,0,3] [] [] t109320 = true := by
  decide +kernel
def t109319 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109319_ok : checkTreeNode 11 72 10 [6,2,5,0,1,0,0,4,0,3] [9] [] t109319 = true := by
  decide +kernel
def t109318 : CertTree := (.conflictDup 5 7 7 10)
theorem t109318_ok : checkTreeNode 11 72 10 [5,2,0,0,1,9,6,4,8,3] [] [] t109318 = true := by
  decide +kernel
def t109317 : CertTree := (.conflictDup 3 5 6 8)
theorem t109317_ok : checkTreeNode 11 72 10 [5,2,0,9,1,0,6,4,8,3] [] [] t109317 = true := by
  decide +kernel
def t109316 : CertTree := (.conflictDup 1 3 8 10)
theorem t109316_ok : checkTreeNode 11 72 10 [5,2,9,0,1,0,6,4,8,3] [] [] t109316 = true := by
  decide +kernel
def t109315 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109315_ok : checkTreeNode 11 72 10 [5,2,0,0,1,0,6,4,8,3] [9] [] t109315 = true := by
  decide +kernel
def t109314 : CertTree := (.conflictDup 0 3 7 9)
theorem t109314_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,0,4,9,3] [] [] t109314 = true := by
  decide +kernel
def t109313 : CertTree := (.conflictDup 0 3 6 8)
theorem t109313_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,9,4,0,3] [] [] t109313 = true := by
  decide +kernel
def t109312 : CertTree := (.advance 4 6 t148661)
theorem t109312_ok : checkTreeNode 11 72 10 [5,2,6,0,1,9,0,4,0,3] [] [] t109312 = true := by
  dsimp only [t109312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148661_ok]
  decide +kernel
def t109311 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t109311_ok : checkTreeNode 11 72 10 [5,2,6,9,1,0,0,4,0,3] [] [] t109311 = true := by
  decide +kernel
def t109310 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t109310_ok : checkTreeNode 11 72 10 [5,2,6,0,1,0,0,4,0,3] [9] [] t109310 = true := by
  decide +kernel
def t69710 : CertTree := (.branch false t109339 [(1,t109340),(3,t109341),(6,t109342)])
theorem t69710_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,0,4,6,5] [] [] t69710 = true := by
  dsimp only [t69710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109339_ok,t109340_ok,t109341_ok,t109342_ok]
  decide +kernel
def t69709 : CertTree := (.branch false t109335 [(1,t109336),(3,t109337),(6,t109338)])
theorem t69709_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,4,8,5] [] [] t69709 = true := by
  dsimp only [t69709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109335_ok,t109336_ok,t109337_ok,t109338_ok]
  decide +kernel
def t69708 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t69708_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,8,4,0,5] [] [] t69708 = true := by
  decide +kernel
def t69707 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69707_ok : checkTreeNode 11 72 9 [3,0,2,8,1,6,0,4,0,5] [] [] t69707 = true := by
  decide +kernel
def t69706 : CertTree := (.branch false t109331 [(3,t109332),(6,t109333),(8,t109334)])
theorem t69706_ok : checkTreeNode 11 72 9 [3,8,2,0,1,6,0,4,0,5] [] [] t69706 = true := by
  dsimp only [t69706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109331_ok,t109332_ok,t109333_ok,t109334_ok]
  decide +kernel
def t69705 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69705_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,4,0,5] [8] [] t69705 = true := by
  decide +kernel
def t69704 : CertTree := (.advance 7 9 t109330)
theorem t69704_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,0,4,5,6] [] [] t69704 = true := by
  dsimp only [t69704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109330_ok]
  decide +kernel
def t69703 : CertTree := (.conflictDup 0 3 6 8)
theorem t69703_ok : checkTreeNode 11 72 9 [3,7,2,0,1,0,4,8,6,5] [] [] t69703 = true := by
  decide +kernel
def t69702 : CertTree := (.conflictDup 0 3 5 7)
theorem t69702_ok : checkTreeNode 11 72 9 [3,7,2,0,1,8,4,0,6,5] [] [] t69702 = true := by
  decide +kernel
def t69701 : CertTree := (.conflictDup 2 5 8 10)
theorem t69701_ok : checkTreeNode 11 72 9 [3,7,2,8,1,0,4,0,6,5] [] [] t69701 = true := by
  decide +kernel
def t69700 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69700_ok : checkTreeNode 11 72 9 [3,7,2,0,1,0,4,0,6,5] [8] [] t69700 = true := by
  decide +kernel
def t69699 : CertTree := (.advance 0 2 t109329)
theorem t69699_ok : checkTreeNode 11 72 9 [3,6,2,0,1,0,4,0,7,5] [] [] t69699 = true := by
  dsimp only [t69699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109329_ok]
  decide +kernel
def t69698 : CertTree := (.conflictDup 0 3 6 8)
theorem t69698_ok : checkTreeNode 11 72 9 [3,7,2,0,1,0,4,8,5,6] [] [] t69698 = true := by
  decide +kernel
def t69697 : CertTree := (.conflictDup 0 3 5 7)
theorem t69697_ok : checkTreeNode 11 72 9 [3,7,2,0,1,8,4,0,5,6] [] [] t69697 = true := by
  decide +kernel
def t69696 : CertTree := (.conflictDup 2 5 8 10)
theorem t69696_ok : checkTreeNode 11 72 9 [3,7,2,8,1,0,4,0,5,6] [] [] t69696 = true := by
  decide +kernel
def t69695 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69695_ok : checkTreeNode 11 72 9 [3,7,2,0,1,0,4,0,5,6] [8] [] t69695 = true := by
  decide +kernel
def t69694 : CertTree := (.branch false t109324 [(2,t109325),(3,t109326),(5,t109327),(7,t109328)])
theorem t69694_ok : checkTreeNode 11 72 9 [6,2,0,0,1,0,5,0,4,3] [] [] t69694 = true := by
  dsimp only [t69694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109324_ok,t109325_ok,t109326_ok,t109327_ok,t109328_ok]
  decide +kernel
def t69693 : CertTree := (.branch false t109319 [(3,t109320),(5,t109321),(6,t109322),(8,t109323)])
theorem t69693_ok : checkTreeNode 11 72 9 [6,2,5,0,1,0,0,4,0,3] [] [] t69693 = true := by
  dsimp only [t69693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109319_ok,t109320_ok,t109321_ok,t109322_ok,t109323_ok]
  decide +kernel
def t69692 : CertTree := (.branch false t109315 [(2,t109316),(3,t109317),(5,t109318)])
theorem t69692_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,6,4,8,3] [] [] t69692 = true := by
  dsimp only [t69692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109315_ok,t109316_ok,t109317_ok,t109318_ok]
  decide +kernel
def t69691 : CertTree := (.dual 10000 [(588,p 0x54a4a0524e292614929134618828c2),(883,p 0xa94940b1c318818c2),(294,p 0x14948b1c318818c2)] [])
theorem t69691_ok : checkTreeNode 11 72 9 [5,2,0,0,1,8,6,4,0,3] [] [] t69691 = true := by
  decide +kernel
def t69690 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69690_ok : checkTreeNode 11 72 9 [5,2,0,8,1,0,6,4,0,3] [] [] t69690 = true := by
  decide +kernel
def t69689 : CertTree := (.conflictDup 1 3 6 8)
theorem t69689_ok : checkTreeNode 11 72 9 [5,2,8,0,1,0,6,4,0,3] [] [] t69689 = true := by
  decide +kernel
def t69688 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69688_ok : checkTreeNode 11 72 9 [5,2,0,0,1,0,6,4,0,3] [8] [] t69688 = true := by
  decide +kernel
def t69687 : CertTree := (.branch false t109310 [(3,t109311),(5,t109312),(6,t109313),(8,t109314)])
theorem t69687_ok : checkTreeNode 11 72 9 [5,2,6,0,1,0,0,4,0,3] [] [] t69687 = true := by
  dsimp only [t69687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109310_ok,t109311_ok,t109312_ok,t109313_ok,t109314_ok]
  decide +kernel
def t37794 : CertTree := (.conflictDup 6 8 8 10)
theorem t37794_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,7,4,6,5] [] [] t37794 = true := by
  decide +kernel
def t37793 : CertTree := (.advance 4 6 t69710)
theorem t37793_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,0,4,6,5] [] [] t37793 = true := by
  dsimp only [t37793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69710_ok]
  decide +kernel
def t37792 : CertTree := (.conflictDup 2 5 7 9)
theorem t37792_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,0,4,6,5] [] [] t37792 = true := by
  decide +kernel
def t37791 : CertTree := (.conflictDup 0 2 7 9)
theorem t37791_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,0,4,6,5] [] [] t37791 = true := by
  decide +kernel
def t37790 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37790_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,0,4,6,5] [7] [] t37790 = true := by
  decide +kernel
def t37789 : CertTree := (.branch false t69705 [(1,t69706),(3,t69707),(6,t69708),(8,t69709)])
theorem t37789_ok : checkTreeNode 11 72 8 [3,0,2,0,1,6,0,4,0,5] [] [] t37789 = true := by
  dsimp only [t37789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69705_ok,t69706_ok,t69707_ok,t69708_ok,t69709_ok]
  decide +kernel
def t37788 : CertTree := (.conflictDup 0 3 7 9)
theorem t37788_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,0,4,7,5] [] [] t37788 = true := by
  decide +kernel
def t37787 : CertTree := (.conflictDup 0 3 6 8)
theorem t37787_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,7,4,0,5] [] [] t37787 = true := by
  decide +kernel
def t37786 : CertTree := (.conflictDup 1 3 4 6)
theorem t37786_ok : checkTreeNode 11 72 8 [3,6,2,0,1,7,0,4,0,5] [] [] t37786 = true := by
  decide +kernel
def t37785 : CertTree := (.conflictDup 1 3 3 5)
theorem t37785_ok : checkTreeNode 11 72 8 [3,6,2,7,1,0,0,4,0,5] [] [] t37785 = true := by
  decide +kernel
def t37784 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37784_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,0,4,0,5] [7] [] t37784 = true := by
  decide +kernel
def t37783 : CertTree := (.conflictDup 6 8 8 10)
theorem t37783_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,7,4,5,6] [] [] t37783 = true := by
  decide +kernel
def t37782 : CertTree := (.advance 4 6 t69704)
theorem t37782_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,0,4,5,6] [] [] t37782 = true := by
  dsimp only [t37782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69704_ok]
  decide +kernel
def t37781 : CertTree := (.conflictDup 2 4 7 9)
theorem t37781_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,0,4,5,6] [] [] t37781 = true := by
  decide +kernel
def t37780 : CertTree := (.conflictDup 1 3 7 9)
theorem t37780_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,0,4,5,6] [] [] t37780 = true := by
  decide +kernel
def t37779 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37779_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,0,4,5,6] [7] [] t37779 = true := by
  decide +kernel
def t37778 : CertTree := (.conflictDup 6 8 8 10)
theorem t37778_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,4,7,6,5] [] [] t37778 = true := by
  decide +kernel
def t37777 : CertTree := (.conflictDup 5 7 8 10)
theorem t37777_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,4,0,6,5] [] [] t37777 = true := by
  decide +kernel
def t37776 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t37776_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,4,0,6,5] [] [] t37776 = true := by
  decide +kernel
def t37775 : CertTree := (.branch false t69700 [(3,t69701),(5,t69702),(7,t69703)])
theorem t37775_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,4,0,6,5] [] [] t37775 = true := by
  dsimp only [t37775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69700_ok,t69701_ok,t69702_ok,t69703_ok]
  decide +kernel
def t37774 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37774_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,4,0,6,5] [7] [] t37774 = true := by
  decide +kernel
def t37773 : CertTree := (.advance 1 3 t69699)
theorem t37773_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,4,0,7,5] [] [] t37773 = true := by
  dsimp only [t37773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69699_ok]
  decide +kernel
def t37772 : CertTree := (.conflictDup 0 3 6 8)
theorem t37772_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,4,7,0,5] [] [] t37772 = true := by
  decide +kernel
def t37771 : CertTree := (.conflictDup 0 3 5 7)
theorem t37771_ok : checkTreeNode 11 72 8 [3,6,2,0,1,7,4,0,0,5] [] [] t37771 = true := by
  decide +kernel
def t37770 : CertTree := (.conflictDup 1 3 3 5)
theorem t37770_ok : checkTreeNode 11 72 8 [3,6,2,7,1,0,4,0,0,5] [] [] t37770 = true := by
  decide +kernel
def t37769 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37769_ok : checkTreeNode 11 72 8 [3,6,2,0,1,0,4,0,0,5] [7] [] t37769 = true := by
  decide +kernel
def t37768 : CertTree := (.conflictDup 6 8 8 10)
theorem t37768_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,4,7,5,6] [] [] t37768 = true := by
  decide +kernel
def t37767 : CertTree := (.conflictDup 5 7 8 10)
theorem t37767_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,4,0,5,6] [] [] t37767 = true := by
  decide +kernel
def t37766 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t37766_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,4,0,5,6] [] [] t37766 = true := by
  decide +kernel
def t37765 : CertTree := (.branch false t69695 [(3,t69696),(5,t69697),(7,t69698)])
theorem t37765_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,4,0,5,6] [] [] t37765 = true := by
  dsimp only [t37765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69695_ok,t69696_ok,t69697_ok,t69698_ok]
  decide +kernel
def t37764 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37764_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,4,0,5,6] [7] [] t37764 = true := by
  decide +kernel
def t37763 : CertTree := (.advance 0 2 t69694)
theorem t37763_ok : checkTreeNode 11 72 8 [6,2,0,0,1,0,5,0,4,3] [] [] t37763 = true := by
  dsimp only [t37763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69694_ok]
  decide +kernel
def t37762 : CertTree := (.advance 0 2 t69693)
theorem t37762_ok : checkTreeNode 11 72 8 [6,2,5,0,1,0,0,4,0,3] [] [] t37762 = true := by
  dsimp only [t37762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69693_ok]
  decide +kernel
def t37761 : CertTree := (.branch false t69688 [(2,t69689),(3,t69690),(5,t69691),(8,t69692)])
theorem t37761_ok : checkTreeNode 11 72 8 [5,2,0,0,1,0,6,4,0,3] [] [] t37761 = true := by
  dsimp only [t37761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69688_ok,t69689_ok,t69690_ok,t69691_ok,t69692_ok]
  decide +kernel
def t37760 : CertTree := (.advance 1 3 t69687)
theorem t37760_ok : checkTreeNode 11 72 8 [5,2,6,0,1,0,0,4,0,3] [] [] t37760 = true := by
  dsimp only [t37760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69687_ok]
  decide +kernel
def t17801 : CertTree := (.branch false t37790 [(1,t37791),(3,t37792),(5,t37793),(6,t37794)])
theorem t17801_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,4,6,5] [] [] t17801 = true := by
  dsimp only [t17801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37790_ok,t37791_ok,t37792_ok,t37793_ok,t37794_ok]
  decide +kernel
def t17800 : CertTree := (.dual 9998 [(247,p 0xa94940a49c990628d1483162882),(185,p 0xa94940a49c990628b1483162882),(617,p 0xa94940a49c990628b1483122082),(247,p 0xa94940a49c890628b1483122082),(185,p 0xa94940a49c88e628b1483122082),(62,p 0x25290e1882)] [])
theorem t17800_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,6,4,0,5] [] [] t17800 = true := by
  decide +kernel
def t17799 : CertTree := (.advance 4 6 t37789)
theorem t17799_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,0,4,0,5] [] [] t17799 = true := by
  dsimp only [t17799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37789_ok]
  decide +kernel
def t17798 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t17798_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,0,4,0,5] [] [] t17798 = true := by
  decide +kernel
def t17797 : CertTree := (.branch false t37784 [(3,t37785),(5,t37786),(6,t37787),(8,t37788)])
theorem t17797_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,0,4,0,5] [] [] t17797 = true := by
  dsimp only [t17797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37784_ok,t37785_ok,t37786_ok,t37787_ok,t37788_ok]
  decide +kernel
def t17796 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17796_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,4,0,5] [6] [] t17796 = true := by
  decide +kernel
def t17795 : CertTree := (.branch false t37779 [(1,t37780),(3,t37781),(5,t37782),(6,t37783)])
theorem t17795_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,4,5,6] [] [] t17795 = true := by
  dsimp only [t17795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37779_ok,t37780_ok,t37781_ok,t37782_ok,t37783_ok]
  decide +kernel
def t17794 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17794_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,6,4,5,0] [] [] t17794 = true := by
  decide +kernel
def t17793 : CertTree := (.dual 10000 [(238,p 0x15294914a41524e612728d18831a3082),(714,p 0x15294914a41524e612728d1883162882),(477,p 0x2a52921ce70e1882),(5238,p 0x5294)] [])
theorem t17793_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,0,4,5,0] [] [] t17793 = true := by
  decide +kernel
def t17792 : CertTree := (.conflictDup 2 5 7 9)
theorem t17792_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,0,4,5,0] [] [] t17792 = true := by
  decide +kernel
def t17791 : CertTree := (.conflictDup 0 2 7 9)
theorem t17791_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,0,4,5,0] [] [] t17791 = true := by
  decide +kernel
def t17790 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17790_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,4,5,0] [6] [] t17790 = true := by
  decide +kernel
def t17789 : CertTree := (.branch false t37774 [(1,t37775),(3,t37776),(5,t37777),(7,t37778)])
theorem t17789_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,4,0,6,5] [] [] t17789 = true := by
  dsimp only [t17789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37774_ok,t37775_ok,t37776_ok,t37777_ok,t37778_ok]
  decide +kernel
def t17788 : CertTree := (.dual 9998 [(247,p 0xa94940a49c990628d1483162882),(185,p 0xa94940a49c990628b1483162882),(617,p 0xa94940a49c990628b1483122082),(247,p 0xa94940a49c890628b1483122082),(185,p 0xa94940a49c88e628b1483122082),(62,p 0x25290e1882)] [])
theorem t17788_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,4,6,0,5] [] [] t17788 = true := by
  decide +kernel
def t17787 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17787_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,4,0,0,5] [] [] t17787 = true := by
  decide +kernel
def t17786 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17786_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,4,0,0,5] [] [] t17786 = true := by
  decide +kernel
def t17785 : CertTree := (.branch false t37769 [(3,t37770),(5,t37771),(7,t37772),(8,t37773)])
theorem t17785_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,4,0,0,5] [] [] t17785 = true := by
  dsimp only [t17785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37769_ok,t37770_ok,t37771_ok,t37772_ok,t37773_ok]
  decide +kernel
def t17784 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17784_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,4,0,0,5] [6] [] t17784 = true := by
  decide +kernel
def t17783 : CertTree := (.branch false t37764 [(1,t37765),(3,t37766),(5,t37767),(7,t37768)])
theorem t17783_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,4,0,5,6] [] [] t17783 = true := by
  dsimp only [t17783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37764_ok,t37765_ok,t37766_ok,t37767_ok,t37768_ok]
  decide +kernel
def t17782 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17782_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,4,6,5,0] [] [] t17782 = true := by
  decide +kernel
def t17781 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t17781_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,4,0,5,0] [] [] t17781 = true := by
  decide +kernel
def t17780 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t17780_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,4,0,5,0] [] [] t17780 = true := by
  decide +kernel
def t17779 : CertTree := (.dual 8 [(1,p 0x54a524a92838f1cc5162906),(1,p 0x54a524990838f1cc5162906)] [])
theorem t17779_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,4,0,5,0] [] [] t17779 = true := by
  decide +kernel
def t17778 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17778_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,4,0,5,0] [6] [] t17778 = true := by
  decide +kernel
def t17777 : CertTree := (.dual 16 [(1,p 0x1324c51a68a310b),(2,p 0xd18c5163863105),(1,p 0x3463145863185),(1,p 0x63183),(2,p 0x3)] [])
theorem t17777_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,5,6,4,3] [] [] t17777 = true := by
  decide +kernel
def t17776 : CertTree := (.conflictDup 4 6 8 10)
theorem t17776_ok : checkTreeNode 11 72 7 [0,2,0,0,1,6,5,0,4,3] [] [] t17776 = true := by
  decide +kernel
def t17775 : CertTree := (.conflictDup 3 5 8 10)
theorem t17775_ok : checkTreeNode 11 72 7 [0,2,0,6,1,0,5,0,4,3] [] [] t17775 = true := by
  decide +kernel
def t17774 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t17774_ok : checkTreeNode 11 72 7 [0,2,6,0,1,0,5,0,4,3] [] [] t17774 = true := by
  decide +kernel
def t17773 : CertTree := (.advance 8 10 t37763)
theorem t17773_ok : checkTreeNode 11 72 7 [6,2,0,0,1,0,5,0,4,3] [] [] t17773 = true := by
  dsimp only [t17773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37763_ok]
  decide +kernel
def t17772 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t17772_ok : checkTreeNode 11 72 7 [0,2,0,0,1,0,5,0,4,3] [6] [] t17772 = true := by
  decide +kernel
def t17771 : CertTree := (.dual 10001 [(667,p 0x2a890628d14830a410b),(666,p 0x2678e628b14830a4107),(1334,p 0x1e68c6287),(666,p 0x3)] [])
theorem t17771_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,0,4,6,3] [] [] t17771 = true := by
  decide +kernel
def t17770 : CertTree := (.dual 10001 [(667,p 0xa94940a49c890628d14830a410b),(666,p 0xa94940949c78e628b14830a4107),(1334,p 0xa4a468c6287),(666,p 0x3)] [])
theorem t17770_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,6,4,0,3] [] [] t17770 = true := by
  decide +kernel
def t17769 : CertTree := (.conflictDup 1 3 4 6)
theorem t17769_ok : checkTreeNode 11 72 7 [0,2,5,0,1,6,0,4,0,3] [] [] t17769 = true := by
  decide +kernel
def t17768 : CertTree := (.conflictDup 1 3 3 5)
theorem t17768_ok : checkTreeNode 11 72 7 [0,2,5,6,1,0,0,4,0,3] [] [] t17768 = true := by
  decide +kernel
def t17767 : CertTree := (.advance 1 3 t37762)
theorem t17767_ok : checkTreeNode 11 72 7 [6,2,5,0,1,0,0,4,0,3] [] [] t17767 = true := by
  dsimp only [t17767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37762_ok]
  decide +kernel
def t17766 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f18830a410b),(2,p 0x1529282a88e628d1483084109),(2,p 0x2a52503cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t17766_ok : checkTreeNode 11 72 7 [0,2,5,0,1,0,0,4,0,3] [6] [] t17766 = true := by
  decide +kernel
def t17765 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t17765_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,0,4,6,3] [] [] t17765 = true := by
  decide +kernel
def t17764 : CertTree := (.advance 0 2 t37761)
theorem t17764_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,6,4,0,3] [] [] t17764 = true := by
  dsimp only [t17764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37761_ok]
  decide +kernel
def t17763 : CertTree := (.conflictDup 0 2 4 6)
theorem t17763_ok : checkTreeNode 11 72 7 [5,2,0,0,1,6,0,4,0,3] [] [] t17763 = true := by
  decide +kernel
def t17762 : CertTree := (.conflictDup 0 2 3 5)
theorem t17762_ok : checkTreeNode 11 72 7 [5,2,0,6,1,0,0,4,0,3] [] [] t17762 = true := by
  decide +kernel
def t17761 : CertTree := (.advance 0 2 t37760)
theorem t17761_ok : checkTreeNode 11 72 7 [5,2,6,0,1,0,0,4,0,3] [] [] t17761 = true := by
  dsimp only [t17761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37760_ok]
  decide +kernel
def t17760 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t17760_ok : checkTreeNode 11 72 7 [5,2,0,0,1,0,0,4,0,3] [6] [] t17760 = true := by
  decide +kernel
def t6363 : CertTree := (.branch false t17796 [(1,t17797),(3,t17798),(5,t17799),(6,t17800),(8,t17801)])
theorem t6363_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,4,0,5] [] [] t6363 = true := by
  dsimp only [t6363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17796_ok,t17797_ok,t17798_ok,t17799_ok,t17800_ok,t17801_ok]
  decide +kernel
def t6362 : CertTree := (.branch false t17790 [(1,t17791),(3,t17792),(5,t17793),(6,t17794),(9,t17795)])
theorem t6362_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,4,5,0] [] [] t6362 = true := by
  dsimp only [t6362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17790_ok,t17791_ok,t17792_ok,t17793_ok,t17794_ok,t17795_ok]
  decide +kernel
def t6361 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6361_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,5,4,0,0] [] [] t6361 = true := by
  decide +kernel
def t6360 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472911c831a3082),(3333,p 0x5494a41084),(2667,p 0x5294)] [])
theorem t6360_ok : checkTreeNode 11 72 6 [3,0,2,0,1,5,0,4,0,0] [] [] t6360 = true := by
  decide +kernel
def t6359 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t6359_ok : checkTreeNode 11 72 6 [3,0,2,5,1,0,0,4,0,0] [] [] t6359 = true := by
  decide +kernel
def t6358 : CertTree := (.dual 10000 [(909,p 0x2aa94941544831468a41852082902),(909,p 0x2aa9294113463142908),(909,p 0x154c94a079a318a),(3637,p 0x5294)] [])
theorem t6358_ok : checkTreeNode 11 72 6 [3,5,2,0,1,0,0,4,0,0] [] [] t6358 = true := by
  decide +kernel
def t6357 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t6357_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,4,0,0] [5] [] t6357 = true := by
  decide +kernel
def t6356 : CertTree := (.branch false t17784 [(1,t17785),(3,t17786),(5,t17787),(7,t17788),(8,t17789)])
theorem t6356_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,4,0,0,5] [] [] t6356 = true := by
  dsimp only [t6356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17784_ok,t17785_ok,t17786_ok,t17787_ok,t17788_ok,t17789_ok]
  decide +kernel
def t6355 : CertTree := (.branch false t17778 [(1,t17779),(3,t17780),(5,t17781),(7,t17782),(9,t17783)])
theorem t6355_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,4,0,5,0] [] [] t6355 = true := by
  dsimp only [t6355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17778_ok,t17779_ok,t17780_ok,t17781_ok,t17782_ok,t17783_ok]
  decide +kernel
def t6354 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6354_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,4,5,0,0] [] [] t6354 = true := by
  decide +kernel
def t6353 : CertTree := (.dual 9998 [(714,p 0x2aaaa520e290614828f1c831a3082),(1429,p 0x55321080a1082)] [])
theorem t6353_ok : checkTreeNode 11 72 6 [3,0,2,0,1,5,4,0,0,0] [] [] t6353 = true := by
  decide +kernel
def t6352 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t6352_ok : checkTreeNode 11 72 6 [3,0,2,5,1,0,4,0,0,0] [] [] t6352 = true := by
  decide +kernel
def t6351 : CertTree := (.dual 4 [(1,p 0xaaa990838f1cc5162906),(1,p 0xaa64210)] [])
theorem t6351_ok : checkTreeNode 11 72 6 [3,5,2,0,1,0,4,0,0,0] [] [] t6351 = true := by
  decide +kernel
def t6350 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6350_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,4,0,0,0] [5] [] t6350 = true := by
  decide +kernel
def t6349 : CertTree := (.dual 10000 [(714,p 0x54f1cc5163863105),(715,p 0x4cd18c5163863105),(2857,p 0x3cd18c5163863105),(714,p 0x1ce7163863105)] [])
theorem t6349_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,5,4,3] [] [] t6349 = true := by
  decide +kernel
def t6348 : CertTree := (.branch false t17772 [(0,t17773),(2,t17774),(3,t17775),(5,t17776),(7,t17777)])
theorem t6348_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,5,0,4,3] [] [] t6348 = true := by
  dsimp only [t6348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17772_ok,t17773_ok,t17774_ok,t17775_ok,t17776_ok,t17777_ok]
  decide +kernel
def t6347 : CertTree := (.dual 10003 [(370,p 0xaaa51cc28e51e68c310d),(371,p 0xaaa51cc28e51e68c310b),(370,p 0x131ce7163863105),(370,p 0x84203863105),(4445,p 0x3)] [])
theorem t6347_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,0,0,4,3] [] [] t6347 = true := by
  decide +kernel
def t6346 : CertTree := (.dual 10003 [(952,p 0xaaa78e628731058a3107),(477,p 0xaa678e628631058a3107),(952,p 0x99e68c6285),(3809,p 0x3)] [])
theorem t6346_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,0,0,4,3] [] [] t6346 = true := by
  decide +kernel
def t6345 : CertTree := (.conflictDup 1 3 8 10)
theorem t6345_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,0,0,4,3] [] [] t6345 = true := by
  decide +kernel
def t6344 : CertTree := (.conflictDup 0 2 8 10)
theorem t6344_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,0,0,4,3] [] [] t6344 = true := by
  decide +kernel
def t6343 : CertTree := (.dual 30 [(1,p 0x1555520c51e68a310b),(2,p 0x155511cc51a5883109),(2,p 0x153cf18c5163863107),(1,p 0xf18c6084205),(9,p 0x3)] [])
theorem t6343_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,0,4,3] [5] [] t6343 = true := by
  decide +kernel
def t6342 : CertTree := (.dual 2 [(1,p 0x44d18c5163863105)] [])
theorem t6342_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,4,5,3] [] [] t6342 = true := by
  decide +kernel
def t6341 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6341_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,5,4,0,3] [] [] t6341 = true := by
  decide +kernel
def t6340 : CertTree := (.dual 9999 [(429,p 0x1529282a51cc28e52268c310d),(285,p 0x1529282a51cc28e51e68c310b),(286,p 0x2a52501ce7163863105),(571,p 0x5494a03863105),(4286,p 0x3)] [])
theorem t6340_ok : checkTreeNode 11 72 6 [0,2,0,0,1,5,0,4,0,3] [] [] t6340 = true := by
  decide +kernel
def t6339 : CertTree := (.dual 10000 [(909,p 0x1529282a890628731058a310b),(909,p 0x1529282268c62863103863105),(909,p 0x129483),(2728,p 0x3)] [])
theorem t6339_ok : checkTreeNode 11 72 6 [0,2,0,5,1,0,0,4,0,3] [] [] t6339 = true := by
  decide +kernel
def t6338 : CertTree := (.branch false t17766 [(0,t17767),(3,t17768),(5,t17769),(6,t17770),(8,t17771)])
theorem t6338_ok : checkTreeNode 11 72 6 [0,2,5,0,1,0,0,4,0,3] [] [] t6338 = true := by
  dsimp only [t6338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17766_ok,t17767_ok,t17768_ok,t17769_ok,t17770_ok,t17771_ok]
  decide +kernel
def t6337 : CertTree := (.branch false t17760 [(2,t17761),(3,t17762),(5,t17763),(6,t17764),(8,t17765)])
theorem t6337_ok : checkTreeNode 11 72 6 [5,2,0,0,1,0,0,4,0,3] [] [] t6337 = true := by
  dsimp only [t6337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17760_ok,t17761_ok,t17762_ok,t17763_ok,t17764_ok,t17765_ok]
  decide +kernel
def t6336 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e68a310b),(2,p 0x2a52505511cc51a5883109),(2,p 0x2a52503cf18c5163863107),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6336_ok : checkTreeNode 11 72 6 [0,2,0,0,1,0,0,4,0,3] [5] [] t6336 = true := by
  decide +kernel
def t1778 : CertTree := (.branch false t6357 [(1,t6358),(3,t6359),(5,t6360),(6,t6361),(8,t6362),(9,t6363)])
theorem t1778_ok : checkTreeNode 11 72 5 [3,0,2,0,1,0,0,4,0,0] [] [] t1778 = true := by
  dsimp only [t1778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6357_ok,t6358_ok,t6359_ok,t6360_ok,t6361_ok,t6362_ok,t6363_ok]
  decide +kernel
def t1777 : CertTree := (.branch false t6350 [(1,t6351),(3,t6352),(5,t6353),(7,t6354),(8,t6355),(9,t6356)])
theorem t1777_ok : checkTreeNode 11 72 5 [3,0,2,0,1,0,4,0,0,0] [] [] t1777 = true := by
  dsimp only [t1777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6350_ok,t6351_ok,t6352_ok,t6353_ok,t6354_ok,t6355_ok,t6356_ok]
  decide +kernel
def t1776 : CertTree := (.dual 9999 [(714,p 0x55555528e614728f1c831a3082),(476,p 0x55321080e1082),(953,p 0x154c84201084),(476,p 0x5494a41084),(952,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t1776_ok : checkTreeNode 11 72 5 [3,0,2,0,1,4,0,0,0,0] [] [] t1776 = true := by
  decide +kernel
def t1775 : CertTree := (.dual 30 [(1,p 0x555555548314398818c3162882),(2,p 0x2aaaaaa2398a18c4122082),(2,p 0x155553cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t1775_ok : checkTreeNode 11 72 5 [3,0,2,4,1,0,0,0,0,0] [] [] t1775 = true := by
  decide +kernel
def t1774 : CertTree := (.dual 8 [(1,p 0x5555513c731458a41852082902),(2,p 0x2a9a279a318a),(2,p 0x2a9a239ce)] [])
theorem t1774_ok : checkTreeNode 11 72 5 [3,4,2,0,1,0,0,0,0,0] [] [] t1774 = true := by
  decide +kernel
def t1773 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f1883162882),(2,p 0xaaaaaa88e628d1483122082),(2,p 0x2aaaa79e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t1773_ok : checkTreeNode 11 72 5 [3,0,2,0,1,0,0,0,0,0] [4] [] t1773 = true := by
  decide +kernel
def t1772 : CertTree := (.branch false t6343 [(0,t6344),(2,t6345),(3,t6346),(5,t6347),(6,t6348),(7,t6349)])
theorem t1772_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,0,4,3] [] [] t1772 = true := by
  dsimp only [t1772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6343_ok,t6344_ok,t6345_ok,t6346_ok,t6347_ok,t6348_ok,t6349_ok]
  decide +kernel
def t1771 : CertTree := (.branch false t6336 [(0,t6337),(2,t6338),(3,t6339),(5,t6340),(6,t6341),(8,t6342)])
theorem t1771_ok : checkTreeNode 11 72 5 [0,2,0,0,1,0,0,4,0,3] [] [] t1771 = true := by
  dsimp only [t1771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6336_ok,t6337_ok,t6338_ok,t6339_ok,t6340_ok,t6341_ok,t6342_ok]
  decide +kernel
end Pure11L72
