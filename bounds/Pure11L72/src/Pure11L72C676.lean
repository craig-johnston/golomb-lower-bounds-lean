import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228711 : CertTree := (.conflictDup 2 5 7 10)
theorem t228711_ok : checkTreeNode 11 72 17 [1,4,10,7,11,2,6,16,9,3] [] [] t228711 = true := by
  decide +kernel
def t228710 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228710_ok : checkTreeNode 11 72 17 [1,4,10,7,11,2,6,0,9,3] [16] [] t228710 = true := by
  decide +kernel
def t226243 : CertTree := (.conflictDup 0 4 6 10)
theorem t226243_ok : checkTreeNode 11 72 16 [1,4,15,8,9,2,12,6,7,3] [] [] t226243 = true := by
  decide +kernel
def t226242 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226242_ok : checkTreeNode 11 72 16 [1,4,0,8,9,2,12,6,7,3] [15] [] t226242 = true := by
  decide +kernel
def t226241 : CertTree := (.conflictDup 0 4 4 9)
theorem t226241_ok : checkTreeNode 11 72 16 [1,4,15,13,7,2,10,6,8,3] [] [] t226241 = true := by
  decide +kernel
def t226240 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t226240_ok : checkTreeNode 11 72 16 [1,4,0,13,7,2,10,6,8,3] [15] [] t226240 = true := by
  decide +kernel
def t226239 : CertTree := (.conflictDup 1 4 7 10)
theorem t226239_ok : checkTreeNode 11 72 16 [1,4,12,9,11,2,6,15,7,3] [14] [] t226239 = true := by
  decide +kernel
def t226238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226238_ok : checkTreeNode 11 72 16 [1,4,12,9,11,2,6,0,7,3] [15,14] [] t226238 = true := by
  decide +kernel
def t226237 : CertTree := (.branch false t228710 [(7,t228711)])
theorem t226237_ok : checkTreeNode 11 72 16 [1,4,10,7,11,2,6,0,9,3] [] [] t226237 = true := by
  dsimp only [t226237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228710_ok,t228711_ok]
  decide +kernel
def t221288 : CertTree := (.branch false t226242 [(2,t226243)])
theorem t221288_ok : checkTreeNode 11 72 15 [1,4,0,8,9,2,12,6,7,3] [] [] t221288 = true := by
  dsimp only [t221288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226242_ok,t226243_ok]
  decide +kernel
def t221287 : CertTree := (.conflictDup 5 7 7 10)
theorem t221287_ok : checkTreeNode 11 72 15 [1,4,0,8,9,2,14,6,7,3] [12] [] t221287 = true := by
  decide +kernel
def t221286 : CertTree := (.conflictDup 0 3 3 6)
theorem t221286_ok : checkTreeNode 11 72 15 [1,4,14,8,9,2,0,6,7,3] [12] [] t221286 = true := by
  decide +kernel
def t221285 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t221285_ok : checkTreeNode 11 72 15 [1,4,0,8,9,2,0,6,7,3] [14,12] [] t221285 = true := by
  decide +kernel
def t221284 : CertTree := (.branch false t226240 [(2,t226241)])
theorem t221284_ok : checkTreeNode 11 72 15 [1,4,0,13,7,2,10,6,8,3] [] [] t221284 = true := by
  dsimp only [t221284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226240_ok,t226241_ok]
  decide +kernel
def t221283 : CertTree := (.conflictDup 2 4 7 9)
theorem t221283_ok : checkTreeNode 11 72 15 [1,4,12,9,11,2,6,14,7,3] [] [] t221283 = true := by
  decide +kernel
def t221282 : CertTree := (.branch false t226238 [(7,t226239)])
theorem t221282_ok : checkTreeNode 11 72 15 [1,4,12,9,11,2,6,0,7,3] [14] [] t221282 = true := by
  dsimp only [t221282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226238_ok,t226239_ok]
  decide +kernel
def t221281 : CertTree := (.conflictDup 1 4 7 10)
theorem t221281_ok : checkTreeNode 11 72 15 [1,4,12,11,7,2,6,14,10,3] [] [] t221281 = true := by
  decide +kernel
def t221280 : CertTree := (.dual 10 [(1,p 0xa9483894184a0a)] [])
theorem t221280_ok : checkTreeNode 11 72 15 [1,4,12,11,7,2,6,0,10,3] [14] [] t221280 = true := by
  decide +kernel
def t221279 : CertTree := (.advance 0 3 t226237)
theorem t221279_ok : checkTreeNode 11 72 15 [1,4,10,7,11,2,6,0,9,3] [] [] t221279 = true := by
  dsimp only [t221279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226237_ok]
  decide +kernel
def t221278 : CertTree := (.conflictDup 1 4 6 8)
theorem t221278_ok : checkTreeNode 11 72 15 [1,4,7,9,0,2,6,14,10,3] [] [] t221278 = true := by
  decide +kernel
def t221277 : CertTree := (.conflictDup 2 4 4 6)
theorem t221277_ok : checkTreeNode 11 72 15 [1,4,7,9,14,2,6,0,10,3] [] [] t221277 = true := by
  decide +kernel
def t221276 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t221276_ok : checkTreeNode 11 72 15 [1,4,7,9,0,2,6,0,10,3] [14] [] t221276 = true := by
  decide +kernel
def t209866 : CertTree := (.advance 5 7 t221288)
theorem t209866_ok : checkTreeNode 11 72 14 [1,4,0,8,9,2,12,6,7,3] [] [] t209866 = true := by
  dsimp only [t209866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221288_ok]
  decide +kernel
def t209865 : CertTree := (.branch false t221285 [(2,t221286),(6,t221287)])
theorem t209865_ok : checkTreeNode 11 72 14 [1,4,0,8,9,2,0,6,7,3] [12] [] t209865 = true := by
  dsimp only [t209865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221285_ok,t221286_ok,t221287_ok]
  decide +kernel
def t209864 : CertTree := (.advance 7 9 t221284)
theorem t209864_ok : checkTreeNode 11 72 14 [1,4,0,13,7,2,10,6,8,3] [] [] t209864 = true := by
  dsimp only [t209864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221284_ok]
  decide +kernel
def t209863 : CertTree := (.conflictDup 1 3 7 10)
theorem t209863_ok : checkTreeNode 11 72 14 [1,4,13,0,7,2,10,6,8,3] [] [] t209863 = true := by
  decide +kernel
def t209862 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t209862_ok : checkTreeNode 11 72 14 [1,4,0,0,7,2,10,6,8,3] [13] [] t209862 = true := by
  decide +kernel
def t209861 : CertTree := (.conflictDup 3 5 7 10)
theorem t209861_ok : checkTreeNode 11 72 14 [1,4,0,13,9,2,6,12,7,3] [] [] t209861 = true := by
  decide +kernel
def t209860 : CertTree := (.conflictDup 0 3 6 8)
theorem t209860_ok : checkTreeNode 11 72 14 [1,4,13,0,9,2,6,12,7,3] [] [] t209860 = true := by
  decide +kernel
def t209859 : CertTree := (.dual 1 [] [])
theorem t209859_ok : checkTreeNode 11 72 14 [1,4,0,0,9,2,6,12,7,3] [13] [] t209859 = true := by
  decide +kernel
def t209858 : CertTree := (.conflictDup 3 6 7 10)
theorem t209858_ok : checkTreeNode 11 72 14 [1,4,0,12,9,2,6,13,7,3] [] [] t209858 = true := by
  decide +kernel
def t209857 : CertTree := (.conflictDup 1 3 4 7)
theorem t209857_ok : checkTreeNode 11 72 14 [1,4,13,12,9,2,6,0,7,3] [] [] t209857 = true := by
  decide +kernel
def t209856 : CertTree := (.dual 1 [] [])
theorem t209856_ok : checkTreeNode 11 72 14 [1,4,0,12,9,2,6,0,7,3] [13] [] t209856 = true := by
  decide +kernel
def t209855 : CertTree := (.branch false t221282 [(7,t221283)])
theorem t209855_ok : checkTreeNode 11 72 14 [1,4,12,9,11,2,6,0,7,3] [] [] t209855 = true := by
  dsimp only [t209855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221282_ok,t221283_ok]
  decide +kernel
def t209854 : CertTree := (.conflictDup 2 4 7 9)
theorem t209854_ok : checkTreeNode 11 72 14 [1,4,11,9,0,2,6,13,7,3] [12] [] t209854 = true := by
  decide +kernel
def t209853 : CertTree := (.conflictDup 1 3 4 6)
theorem t209853_ok : checkTreeNode 11 72 14 [1,4,11,9,13,2,6,0,7,3] [12] [] t209853 = true := by
  decide +kernel
def t209852 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209852_ok : checkTreeNode 11 72 14 [1,4,11,9,0,2,6,0,7,3] [13,12] [] t209852 = true := by
  decide +kernel
def t209851 : CertTree := (.branch false t221280 [(7,t221281)])
theorem t209851_ok : checkTreeNode 11 72 14 [1,4,12,11,7,2,6,0,10,3] [] [] t209851 = true := by
  dsimp only [t209851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221280_ok,t221281_ok]
  decide +kernel
def t209850 : CertTree := (.conflictDup 2 4 7 9)
theorem t209850_ok : checkTreeNode 11 72 14 [1,4,13,10,7,2,6,12,11,3] [] [] t209850 = true := by
  decide +kernel
def t209849 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209849_ok : checkTreeNode 11 72 14 [1,4,0,10,7,2,6,12,11,3] [13] [] t209849 = true := by
  decide +kernel
def t209848 : CertTree := (.advance 1 3 t221279)
theorem t209848_ok : checkTreeNode 11 72 14 [1,4,10,7,11,2,6,0,9,3] [] [] t209848 = true := by
  dsimp only [t209848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221279_ok]
  decide +kernel
def t209847 : CertTree := (.branch false t221276 [(4,t221277),(7,t221278)])
theorem t209847_ok : checkTreeNode 11 72 14 [1,4,7,9,0,2,6,0,10,3] [] [] t209847 = true := by
  dsimp only [t209847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221276_ok,t221277_ok,t221278_ok]
  decide +kernel
def t187726 : CertTree := (.conflictDup 3 6 6 9)
theorem t187726_ok : checkTreeNode 11 72 13 [1,4,0,8,12,2,9,6,7,3] [] [] t187726 = true := by
  decide +kernel
def t187725 : CertTree := (.conflictDup 1 3 7 10)
theorem t187725_ok : checkTreeNode 11 72 13 [1,4,12,8,0,2,9,6,7,3] [] [] t187725 = true := by
  decide +kernel
def t187724 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187724_ok : checkTreeNode 11 72 13 [1,4,0,8,0,2,9,6,7,3] [12] [] t187724 = true := by
  decide +kernel
def t187723 : CertTree := (.advance 7 9 t209866)
theorem t187723_ok : checkTreeNode 11 72 13 [1,4,0,8,9,2,12,6,7,3] [] [] t187723 = true := by
  dsimp only [t187723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209866_ok]
  decide +kernel
def t187722 : CertTree := (.conflictDup 1 3 7 10)
theorem t187722_ok : checkTreeNode 11 72 13 [1,4,12,8,9,2,0,6,7,3] [] [] t187722 = true := by
  decide +kernel
def t187721 : CertTree := (.advance 7 9 t209865)
theorem t187721_ok : checkTreeNode 11 72 13 [1,4,0,8,9,2,0,6,7,3] [12] [] t187721 = true := by
  dsimp only [t187721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209865_ok]
  decide +kernel
def t187720 : CertTree := (.conflictDup 5 8 8 10)
theorem t187720_ok : checkTreeNode 11 72 13 [1,4,0,11,8,2,7,6,12,3] [] [] t187720 = true := by
  decide +kernel
def t187719 : CertTree := (.conflictDup 2 4 4 8)
theorem t187719_ok : checkTreeNode 11 72 13 [1,4,12,11,8,2,7,6,0,3] [] [] t187719 = true := by
  decide +kernel
def t187718 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187718_ok : checkTreeNode 11 72 13 [1,4,0,11,8,2,7,6,0,3] [12] [] t187718 = true := by
  decide +kernel
def t187717 : CertTree := (.branch false t209862 [(2,t209863),(3,t209864)])
theorem t187717_ok : checkTreeNode 11 72 13 [1,4,0,0,7,2,10,6,8,3] [] [] t187717 = true := by
  dsimp only [t187717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209862_ok,t209863_ok,t209864_ok]
  decide +kernel
def t187716 : CertTree := (.conflictDup 3 5 7 9)
theorem t187716_ok : checkTreeNode 11 72 13 [1,4,0,11,7,2,8,6,12,3] [] [] t187716 = true := by
  decide +kernel
def t187715 : CertTree := (.conflictDup 1 3 5 8)
theorem t187715_ok : checkTreeNode 11 72 13 [1,4,12,11,7,2,8,6,0,3] [] [] t187715 = true := by
  decide +kernel
def t187714 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187714_ok : checkTreeNode 11 72 13 [1,4,0,11,7,2,8,6,0,3] [12] [] t187714 = true := by
  decide +kernel
def t187713 : CertTree := (.conflictDup 3 6 6 10)
theorem t187713_ok : checkTreeNode 11 72 13 [1,4,0,11,12,2,6,9,7,3] [] [] t187713 = true := by
  decide +kernel
def t187712 : CertTree := (.conflictDup 1 3 7 9)
theorem t187712_ok : checkTreeNode 11 72 13 [1,4,12,11,0,2,6,9,7,3] [] [] t187712 = true := by
  decide +kernel
def t187711 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187711_ok : checkTreeNode 11 72 13 [1,4,0,11,0,2,6,9,7,3] [12] [] t187711 = true := by
  decide +kernel
def t187710 : CertTree := (.branch false t209859 [(2,t209860),(3,t209861)])
theorem t187710_ok : checkTreeNode 11 72 13 [1,4,0,0,9,2,6,12,7,3] [] [] t187710 = true := by
  dsimp only [t187710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209859_ok,t209860_ok,t209861_ok]
  decide +kernel
def t187709 : CertTree := (.branch false t209856 [(2,t209857),(7,t209858)])
theorem t187709_ok : checkTreeNode 11 72 13 [1,4,0,12,9,2,6,0,7,3] [] [] t187709 = true := by
  dsimp only [t187709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209856_ok,t209857_ok,t209858_ok]
  decide +kernel
def t187708 : CertTree := (.conflictDup 0 3 4 7)
theorem t187708_ok : checkTreeNode 11 72 13 [1,4,12,0,9,2,6,0,7,3] [] [] t187708 = true := by
  decide +kernel
def t187707 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t187707_ok : checkTreeNode 11 72 13 [1,4,0,0,9,2,6,0,7,3] [12] [] t187707 = true := by
  decide +kernel
def t187706 : CertTree := (.conflictDup 3 5 7 10)
theorem t187706_ok : checkTreeNode 11 72 13 [1,4,0,9,12,2,6,11,7,3] [] [] t187706 = true := by
  decide +kernel
def t187705 : CertTree := (.conflictDup 2 4 7 10)
theorem t187705_ok : checkTreeNode 11 72 13 [1,4,12,9,0,2,6,11,7,3] [] [] t187705 = true := by
  decide +kernel
def t187704 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187704_ok : checkTreeNode 11 72 13 [1,4,0,9,0,2,6,11,7,3] [12] [] t187704 = true := by
  decide +kernel
def t187703 : CertTree := (.conflictDup 3 6 7 10)
theorem t187703_ok : checkTreeNode 11 72 13 [1,4,0,9,11,2,6,12,7,3] [] [] t187703 = true := by
  decide +kernel
def t187702 : CertTree := (.advance 4 6 t209855)
theorem t187702_ok : checkTreeNode 11 72 13 [1,4,12,9,11,2,6,0,7,3] [] [] t187702 = true := by
  dsimp only [t187702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209855_ok]
  decide +kernel
def t187701 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187701_ok : checkTreeNode 11 72 13 [1,4,0,9,11,2,6,0,7,3] [12] [] t187701 = true := by
  decide +kernel
def t187700 : CertTree := (.conflictDup 0 4 6 9)
theorem t187700_ok : checkTreeNode 11 72 13 [1,4,11,9,0,2,6,12,7,3] [] [] t187700 = true := by
  decide +kernel
def t187699 : CertTree := (.conflictDup 2 4 4 7)
theorem t187699_ok : checkTreeNode 11 72 13 [1,4,11,9,12,2,6,0,7,3] [] [] t187699 = true := by
  decide +kernel
def t187698 : CertTree := (.branch false t209852 [(4,t209853),(7,t209854)])
theorem t187698_ok : checkTreeNode 11 72 13 [1,4,11,9,0,2,6,0,7,3] [12] [] t187698 = true := by
  dsimp only [t187698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209852_ok,t209853_ok,t209854_ok]
  decide +kernel
def t187697 : CertTree := (.conflictDup 0 3 4 6)
theorem t187697_ok : checkTreeNode 11 72 13 [1,4,9,0,12,2,6,11,7,3] [] [] t187697 = true := by
  decide +kernel
def t187696 : CertTree := (.conflictDup 2 4 7 10)
theorem t187696_ok : checkTreeNode 11 72 13 [1,4,9,12,0,2,6,11,7,3] [] [] t187696 = true := by
  decide +kernel
def t187695 : CertTree := (.dual 5 [(1,p 0xf24420c2104),(1,p 0x6922106)] [])
theorem t187695_ok : checkTreeNode 11 72 13 [1,4,9,0,0,2,6,11,7,3] [12] [] t187695 = true := by
  decide +kernel
def t187694 : CertTree := (.conflictDup 0 4 6 9)
theorem t187694_ok : checkTreeNode 11 72 13 [1,4,9,11,0,2,6,12,7,3] [] [] t187694 = true := by
  decide +kernel
def t187693 : CertTree := (.conflictDup 2 4 4 7)
theorem t187693_ok : checkTreeNode 11 72 13 [1,4,9,11,12,2,6,0,7,3] [] [] t187693 = true := by
  decide +kernel
def t187692 : CertTree := (.dual 10 [(1,p 0x2a520e25061e3948),(2,p 0x8420314a)] [])
theorem t187692_ok : checkTreeNode 11 72 13 [1,4,9,11,0,2,6,0,7,3] [12] [] t187692 = true := by
  decide +kernel
def t187691 : CertTree := (.conflictDup 5 8 8 10)
theorem t187691_ok : checkTreeNode 11 72 13 [1,4,0,10,9,2,6,7,12,3] [] [] t187691 = true := by
  decide +kernel
def t187690 : CertTree := (.conflictDup 0 3 4 7)
theorem t187690_ok : checkTreeNode 11 72 13 [1,4,12,10,9,2,6,7,0,3] [] [] t187690 = true := by
  decide +kernel
def t187689 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t187689_ok : checkTreeNode 11 72 13 [1,4,0,10,9,2,6,7,0,3] [12] [] t187689 = true := by
  decide +kernel
def t187688 : CertTree := (.conflictDup 3 6 7 9)
theorem t187688_ok : checkTreeNode 11 72 13 [1,4,0,12,7,2,6,11,10,3] [] [] t187688 = true := by
  decide +kernel
def t187687 : CertTree := (.conflictDup 0 3 6 8)
theorem t187687_ok : checkTreeNode 11 72 13 [1,4,12,0,7,2,6,11,10,3] [] [] t187687 = true := by
  decide +kernel
def t187686 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187686_ok : checkTreeNode 11 72 13 [1,4,0,0,7,2,6,11,10,3] [12] [] t187686 = true := by
  decide +kernel
def t187685 : CertTree := (.conflictDup 3 5 6 8)
theorem t187685_ok : checkTreeNode 11 72 13 [1,4,0,11,7,2,6,12,10,3] [] [] t187685 = true := by
  decide +kernel
def t187684 : CertTree := (.advance 8 10 t209851)
theorem t187684_ok : checkTreeNode 11 72 13 [1,4,12,11,7,2,6,0,10,3] [] [] t187684 = true := by
  dsimp only [t187684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209851_ok]
  decide +kernel
def t187683 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187683_ok : checkTreeNode 11 72 13 [1,4,0,11,7,2,6,0,10,3] [12] [] t187683 = true := by
  decide +kernel
def t187682 : CertTree := (.conflictDup 3 6 7 9)
theorem t187682_ok : checkTreeNode 11 72 13 [1,4,0,12,7,2,6,10,11,3] [] [] t187682 = true := by
  decide +kernel
def t187681 : CertTree := (.conflictDup 1 3 6 8)
theorem t187681_ok : checkTreeNode 11 72 13 [1,4,12,0,7,2,6,10,11,3] [] [] t187681 = true := by
  decide +kernel
def t187680 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t187680_ok : checkTreeNode 11 72 13 [1,4,0,0,7,2,6,10,11,3] [12] [] t187680 = true := by
  decide +kernel
def t187679 : CertTree := (.branch false t209849 [(2,t209850)])
theorem t187679_ok : checkTreeNode 11 72 13 [1,4,0,10,7,2,6,12,11,3] [] [] t187679 = true := by
  dsimp only [t187679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209849_ok,t209850_ok]
  decide +kernel
def t187678 : CertTree := (.conflictDup 0 3 3 5)
theorem t187678_ok : checkTreeNode 11 72 13 [1,4,12,10,7,2,6,0,11,3] [] [] t187678 = true := by
  decide +kernel
def t187677 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187677_ok : checkTreeNode 11 72 13 [1,4,0,10,7,2,6,0,11,3] [12] [] t187677 = true := by
  decide +kernel
def t187676 : CertTree := (.advance 4 6 t209848)
theorem t187676_ok : checkTreeNode 11 72 13 [1,4,10,7,11,2,6,0,9,3] [] [] t187676 = true := by
  dsimp only [t187676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209848_ok]
  decide +kernel
def t187675 : CertTree := (.conflictDup 3 6 6 8)
theorem t187675_ok : checkTreeNode 11 72 13 [1,4,0,7,9,2,6,12,10,3] [] [] t187675 = true := by
  decide +kernel
def t187674 : CertTree := (.conflictDup 0 3 4 7)
theorem t187674_ok : checkTreeNode 11 72 13 [1,4,12,7,9,2,6,0,10,3] [] [] t187674 = true := by
  decide +kernel
def t187673 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187673_ok : checkTreeNode 11 72 13 [1,4,0,7,9,2,6,0,10,3] [12] [] t187673 = true := by
  decide +kernel
def t187672 : CertTree := (.advance 8 10 t209847)
theorem t187672_ok : checkTreeNode 11 72 13 [1,4,7,9,0,2,6,0,10,3] [] [] t187672 = true := by
  dsimp only [t187672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209847_ok]
  decide +kernel
def t156825 : CertTree := (.branch false t187724 [(2,t187725),(4,t187726)])
theorem t156825_ok : checkTreeNode 11 72 12 [1,4,0,8,0,2,9,6,7,3] [] [] t156825 = true := by
  dsimp only [t156825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187724_ok,t187725_ok,t187726_ok]
  decide +kernel
def t156824 : CertTree := (.branch false t187721 [(2,t187722),(6,t187723)])
theorem t156824_ok : checkTreeNode 11 72 12 [1,4,0,8,9,2,0,6,7,3] [] [] t156824 = true := by
  dsimp only [t156824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187721_ok,t187722_ok,t187723_ok]
  decide +kernel
def t156823 : CertTree := (.conflictDup 4 7 7 9)
theorem t156823_ok : checkTreeNode 11 72 12 [1,4,0,0,8,2,7,6,11,3] [] [] t156823 = true := by
  decide +kernel
def t156822 : CertTree := (.branch false t187718 [(2,t187719),(8,t187720)])
theorem t156822_ok : checkTreeNode 11 72 12 [1,4,0,11,8,2,7,6,0,3] [] [] t156822 = true := by
  dsimp only [t156822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187718_ok,t187719_ok,t187720_ok]
  decide +kernel
def t156821 : CertTree := (.conflictDup 1 3 5 8)
theorem t156821_ok : checkTreeNode 11 72 12 [1,4,11,0,8,2,7,6,0,3] [] [] t156821 = true := by
  decide +kernel
def t156820 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156820_ok : checkTreeNode 11 72 12 [1,4,0,0,8,2,7,6,0,3] [11] [] t156820 = true := by
  decide +kernel
def t156819 : CertTree := (.conflictDup 3 6 7 10)
theorem t156819_ok : checkTreeNode 11 72 12 [1,4,0,8,10,2,7,6,11,3] [] [] t156819 = true := by
  decide +kernel
def t156818 : CertTree := (.conflictDup 1 3 5 8)
theorem t156818_ok : checkTreeNode 11 72 12 [1,4,11,8,10,2,7,6,0,3] [] [] t156818 = true := by
  decide +kernel
def t156817 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156817_ok : checkTreeNode 11 72 12 [1,4,0,8,10,2,7,6,0,3] [11] [] t156817 = true := by
  decide +kernel
def t156816 : CertTree := (.advance 5 7 t187717)
theorem t156816_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,10,6,8,3] [] [] t156816 = true := by
  dsimp only [t156816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187717_ok]
  decide +kernel
def t156815 : CertTree := (.conflictDup 6 8 8 10)
theorem t156815_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,8,6,11,3] [] [] t156815 = true := by
  decide +kernel
def t156814 : CertTree := (.branch false t187714 [(2,t187715),(8,t187716)])
theorem t156814_ok : checkTreeNode 11 72 12 [1,4,0,11,7,2,8,6,0,3] [] [] t156814 = true := by
  dsimp only [t156814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187714_ok,t187715_ok,t187716_ok]
  decide +kernel
def t156813 : CertTree := (.conflictDup 0 3 5 8)
theorem t156813_ok : checkTreeNode 11 72 12 [1,4,11,0,7,2,8,6,0,3] [] [] t156813 = true := by
  decide +kernel
def t156812 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156812_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,8,6,0,3] [11] [] t156812 = true := by
  decide +kernel
def t156811 : CertTree := (.conflictDup 5 7 8 10)
theorem t156811_ok : checkTreeNode 11 72 12 [1,4,0,8,7,2,11,6,10,3] [] [] t156811 = true := by
  decide +kernel
def t156810 : CertTree := (.conflictDup 2 4 7 10)
theorem t156810_ok : checkTreeNode 11 72 12 [1,4,11,8,7,2,0,6,10,3] [] [] t156810 = true := by
  decide +kernel
def t156809 : CertTree := (.dual 10003 [(667,p 0xa94730939441c834618830c2),(666,p 0x1e39cc1c318818c2)] [])
theorem t156809_ok : checkTreeNode 11 72 12 [1,4,0,8,7,2,0,6,10,3] [11] [] t156809 = true := by
  decide +kernel
def t156808 : CertTree := (.conflictDup 3 6 7 9)
theorem t156808_ok : checkTreeNode 11 72 12 [1,4,0,8,7,2,10,6,11,3] [] [] t156808 = true := by
  decide +kernel
def t156807 : CertTree := (.conflictDup 0 3 6 8)
theorem t156807_ok : checkTreeNode 11 72 12 [1,4,11,8,7,2,10,6,0,3] [] [] t156807 = true := by
  decide +kernel
def t156806 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156806_ok : checkTreeNode 11 72 12 [1,4,0,8,7,2,10,6,0,3] [11] [] t156806 = true := by
  decide +kernel
def t156805 : CertTree := (.conflictDup 3 5 7 9)
theorem t156805_ok : checkTreeNode 11 72 12 [1,4,8,10,7,2,0,6,11,3] [] [] t156805 = true := by
  decide +kernel
def t156804 : CertTree := (.conflictDup 3 5 6 8)
theorem t156804_ok : checkTreeNode 11 72 12 [1,4,8,10,7,2,11,6,0,3] [] [] t156804 = true := by
  decide +kernel
def t156803 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t156803_ok : checkTreeNode 11 72 12 [1,4,8,10,7,2,0,6,0,3] [11] [] t156803 = true := by
  decide +kernel
def t156802 : CertTree := (.conflictDup 3 5 7 10)
theorem t156802_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,8,6,9,3] [] [] t156802 = true := by
  decide +kernel
def t156801 : CertTree := (.conflictDup 2 4 7 10)
theorem t156801_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,8,6,9,3] [] [] t156801 = true := by
  decide +kernel
def t156800 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156800_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,8,6,9,3] [11] [] t156800 = true := by
  decide +kernel
def t156799 : CertTree := (.conflictDup 4 7 7 10)
theorem t156799_ok : checkTreeNode 11 72 12 [1,4,0,0,11,2,6,9,7,3] [] [] t156799 = true := by
  decide +kernel
def t156798 : CertTree := (.branch false t187711 [(2,t187712),(4,t187713)])
theorem t156798_ok : checkTreeNode 11 72 12 [1,4,0,11,0,2,6,9,7,3] [] [] t156798 = true := by
  dsimp only [t156798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187711_ok,t187712_ok,t187713_ok]
  decide +kernel
def t156797 : CertTree := (.conflictDup 0 3 7 9)
theorem t156797_ok : checkTreeNode 11 72 12 [1,4,11,0,0,2,6,9,7,3] [] [] t156797 = true := by
  decide +kernel
def t156796 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t156796_ok : checkTreeNode 11 72 12 [1,4,0,0,0,2,6,9,7,3] [11] [] t156796 = true := by
  decide +kernel
def t156795 : CertTree := (.branch false t187707 [(2,t187708),(3,t187709),(7,t187710)])
theorem t156795_ok : checkTreeNode 11 72 12 [1,4,0,0,9,2,6,0,7,3] [] [] t156795 = true := by
  dsimp only [t156795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187707_ok,t187708_ok,t187709_ok,t187710_ok]
  decide +kernel
def t156794 : CertTree := (.branch false t187704 [(2,t187705),(4,t187706)])
theorem t156794_ok : checkTreeNode 11 72 12 [1,4,0,9,0,2,6,11,7,3] [] [] t156794 = true := by
  dsimp only [t156794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187704_ok,t187705_ok,t187706_ok]
  decide +kernel
def t156793 : CertTree := (.branch false t187701 [(2,t187702),(7,t187703)])
theorem t156793_ok : checkTreeNode 11 72 12 [1,4,0,9,11,2,6,0,7,3] [] [] t156793 = true := by
  dsimp only [t156793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187701_ok,t187702_ok,t187703_ok]
  decide +kernel
def t156792 : CertTree := (.branch false t187698 [(4,t187699),(7,t187700)])
theorem t156792_ok : checkTreeNode 11 72 12 [1,4,11,9,0,2,6,0,7,3] [] [] t156792 = true := by
  dsimp only [t156792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187698_ok,t187699_ok,t187700_ok]
  decide +kernel
def t156791 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e394824418820c2),(2500,p 0x10840629418c6)] [])
theorem t156791_ok : checkTreeNode 11 72 12 [1,4,0,9,0,2,6,0,7,3] [11] [] t156791 = true := by
  decide +kernel
def t156790 : CertTree := (.branch false t187695 [(3,t187696),(4,t187697)])
theorem t156790_ok : checkTreeNode 11 72 12 [1,4,9,0,0,2,6,11,7,3] [] [] t156790 = true := by
  dsimp only [t156790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187695_ok,t187696_ok,t187697_ok]
  decide +kernel
def t156789 : CertTree := (.conflictDup 1 3 4 6)
theorem t156789_ok : checkTreeNode 11 72 12 [1,4,9,0,11,2,6,0,7,3] [] [] t156789 = true := by
  decide +kernel
def t156788 : CertTree := (.branch false t187692 [(4,t187693),(7,t187694)])
theorem t156788_ok : checkTreeNode 11 72 12 [1,4,9,11,0,2,6,0,7,3] [] [] t156788 = true := by
  dsimp only [t156788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187692_ok,t187693_ok,t187694_ok]
  decide +kernel
def t156787 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t156787_ok : checkTreeNode 11 72 12 [1,4,9,0,0,2,6,0,7,3] [11] [] t156787 = true := by
  decide +kernel
def t156786 : CertTree := (.conflictDup 4 7 7 10)
theorem t156786_ok : checkTreeNode 11 72 12 [1,4,0,10,11,2,6,7,9,3] [] [] t156786 = true := by
  decide +kernel
def t156785 : CertTree := (.conflictDup 0 3 7 9)
theorem t156785_ok : checkTreeNode 11 72 12 [1,4,11,10,0,2,6,7,9,3] [] [] t156785 = true := by
  decide +kernel
def t156784 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156784_ok : checkTreeNode 11 72 12 [1,4,0,10,0,2,6,7,9,3] [11] [] t156784 = true := by
  decide +kernel
def t156783 : CertTree := (.branch false t187689 [(2,t187690),(8,t187691)])
theorem t156783_ok : checkTreeNode 11 72 12 [1,4,0,10,9,2,6,7,0,3] [] [] t156783 = true := by
  dsimp only [t156783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187689_ok,t187690_ok,t187691_ok]
  decide +kernel
def t156782 : CertTree := (.conflictDup 3 6 7 10)
theorem t156782_ok : checkTreeNode 11 72 12 [1,4,0,9,10,2,6,7,11,3] [] [] t156782 = true := by
  decide +kernel
def t156781 : CertTree := (.conflictDup 1 3 5 8)
theorem t156781_ok : checkTreeNode 11 72 12 [1,4,11,9,10,2,6,7,0,3] [] [] t156781 = true := by
  decide +kernel
def t156780 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156780_ok : checkTreeNode 11 72 12 [1,4,0,9,10,2,6,7,0,3] [11] [] t156780 = true := by
  decide +kernel
def t156779 : CertTree := (.branch false t187686 [(2,t187687),(3,t187688)])
theorem t156779_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,6,11,10,3] [] [] t156779 = true := by
  dsimp only [t156779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187686_ok,t187687_ok,t187688_ok]
  decide +kernel
def t156778 : CertTree := (.branch false t187683 [(2,t187684),(7,t187685)])
theorem t156778_ok : checkTreeNode 11 72 12 [1,4,0,11,7,2,6,0,10,3] [] [] t156778 = true := by
  dsimp only [t156778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187683_ok,t187684_ok,t187685_ok]
  decide +kernel
def t156777 : CertTree := (.conflictDup 1 3 4 7)
theorem t156777_ok : checkTreeNode 11 72 12 [1,4,11,0,7,2,6,0,10,3] [] [] t156777 = true := by
  decide +kernel
def t156776 : CertTree := (.dual 11 [(1,p 0x2a520e290610828f34518828c2)] [])
theorem t156776_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,6,0,10,3] [11] [] t156776 = true := by
  decide +kernel
def t156775 : CertTree := (.branch false t187680 [(2,t187681),(3,t187682)])
theorem t156775_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,6,10,11,3] [] [] t156775 = true := by
  dsimp only [t156775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187680_ok,t187681_ok,t187682_ok]
  decide +kernel
def t156774 : CertTree := (.conflictDup 3 5 5 8)
theorem t156774_ok : checkTreeNode 11 72 12 [1,4,0,11,7,2,6,10,0,3] [] [] t156774 = true := by
  decide +kernel
def t156773 : CertTree := (.conflictDup 0 3 6 8)
theorem t156773_ok : checkTreeNode 11 72 12 [1,4,11,0,7,2,6,10,0,3] [] [] t156773 = true := by
  decide +kernel
def t156772 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t156772_ok : checkTreeNode 11 72 12 [1,4,0,0,7,2,6,10,0,3] [11] [] t156772 = true := by
  decide +kernel
def t156771 : CertTree := (.branch false t187677 [(2,t187678),(7,t187679)])
theorem t156771_ok : checkTreeNode 11 72 12 [1,4,0,10,7,2,6,0,11,3] [] [] t156771 = true := by
  dsimp only [t156771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187677_ok,t187678_ok,t187679_ok]
  decide +kernel
def t156770 : CertTree := (.conflictDup 3 5 6 8)
theorem t156770_ok : checkTreeNode 11 72 12 [1,4,0,10,7,2,6,11,0,3] [] [] t156770 = true := by
  decide +kernel
def t156769 : CertTree := (.conflictDup 1 3 4 7)
theorem t156769_ok : checkTreeNode 11 72 12 [1,4,11,10,7,2,6,0,0,3] [] [] t156769 = true := by
  decide +kernel
def t156768 : CertTree := (.dual 15 [(1,p 0x555290714830a41442083c718838c2)] [])
theorem t156768_ok : checkTreeNode 11 72 12 [1,4,0,10,7,2,6,0,0,3] [11] [] t156768 = true := by
  decide +kernel
def t156767 : CertTree := (.conflictDup 4 7 7 9)
theorem t156767_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,6,10,9,3] [] [] t156767 = true := by
  decide +kernel
def t156766 : CertTree := (.conflictDup 1 4 7 10)
theorem t156766_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,6,10,9,3] [] [] t156766 = true := by
  decide +kernel
def t156765 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t156765_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,6,10,9,3] [11] [] t156765 = true := by
  decide +kernel
def t156764 : CertTree := (.conflictDup 2 4 6 8)
theorem t156764_ok : checkTreeNode 11 72 12 [1,4,10,7,0,2,6,11,9,3] [] [] t156764 = true := by
  decide +kernel
def t156763 : CertTree := (.advance 8 10 t187676)
theorem t156763_ok : checkTreeNode 11 72 12 [1,4,10,7,11,2,6,0,9,3] [] [] t156763 = true := by
  dsimp only [t156763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187676_ok]
  decide +kernel
def t156762 : CertTree := (.dual 9998 [(833,p 0x2a520e29061e3948),(2500,p 0x8420314a)] [])
theorem t156762_ok : checkTreeNode 11 72 12 [1,4,10,7,0,2,6,0,9,3] [11] [] t156762 = true := by
  decide +kernel
def t156761 : CertTree := (.conflictDup 4 6 8 10)
theorem t156761_ok : checkTreeNode 11 72 12 [1,4,0,7,11,2,6,9,10,3] [] [] t156761 = true := by
  decide +kernel
def t156760 : CertTree := (.conflictDup 1 4 7 10)
theorem t156760_ok : checkTreeNode 11 72 12 [1,4,11,7,0,2,6,9,10,3] [] [] t156760 = true := by
  decide +kernel
def t156759 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156759_ok : checkTreeNode 11 72 12 [1,4,0,7,0,2,6,9,10,3] [11] [] t156759 = true := by
  decide +kernel
def t156758 : CertTree := (.branch false t187673 [(2,t187674),(7,t187675)])
theorem t156758_ok : checkTreeNode 11 72 12 [1,4,0,7,9,2,6,0,10,3] [] [] t156758 = true := by
  dsimp only [t156758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187673_ok,t187674_ok,t187675_ok]
  decide +kernel
def t156757 : CertTree := (.advance 0 3 t187672)
theorem t156757_ok : checkTreeNode 11 72 12 [1,4,7,9,0,2,6,0,10,3] [] [] t156757 = true := by
  dsimp only [t156757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187672_ok]
  decide +kernel
def t119720 : CertTree := (.advance 5 7 t156825)
theorem t119720_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,9,6,7,3] [] [] t119720 = true := by
  dsimp only [t119720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156825_ok]
  decide +kernel
def t119719 : CertTree := (.advance 4 6 t156824)
theorem t119719_ok : checkTreeNode 11 72 11 [1,4,0,8,9,2,0,6,7,3] [] [] t119719 = true := by
  dsimp only [t119719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156824_ok]
  decide +kernel
def t119718 : CertTree := (.branch false t156820 [(2,t156821),(3,t156822),(8,t156823)])
theorem t119718_ok : checkTreeNode 11 72 11 [1,4,0,0,8,2,7,6,0,3] [] [] t119718 = true := by
  dsimp only [t119718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156820_ok,t156821_ok,t156822_ok,t156823_ok]
  decide +kernel
def t119717 : CertTree := (.conflictDup 6 8 8 10)
theorem t119717_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,7,6,10,3] [] [] t119717 = true := by
  decide +kernel
def t119716 : CertTree := (.branch false t156817 [(2,t156818),(8,t156819)])
theorem t119716_ok : checkTreeNode 11 72 11 [1,4,0,8,10,2,7,6,0,3] [] [] t119716 = true := by
  dsimp only [t119716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156817_ok,t156818_ok,t156819_ok]
  decide +kernel
def t119715 : CertTree := (.conflictDup 0 3 5 8)
theorem t119715_ok : checkTreeNode 11 72 11 [1,4,10,8,0,2,7,6,0,3] [] [] t119715 = true := by
  decide +kernel
def t119714 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t119714_ok : checkTreeNode 11 72 11 [1,4,0,8,0,2,7,6,0,3] [10] [] t119714 = true := by
  decide +kernel
def t119713 : CertTree := (.advance 8 10 t156816)
theorem t119713_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,10,6,8,3] [] [] t119713 = true := by
  dsimp only [t119713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156816_ok]
  decide +kernel
def t119712 : CertTree := (.conflictDup 3 5 7 10)
theorem t119712_ok : checkTreeNode 11 72 11 [1,4,0,10,7,2,0,6,8,3] [] [] t119712 = true := by
  decide +kernel
def t119711 : CertTree := (.conflictDup 1 3 7 9)
theorem t119711_ok : checkTreeNode 11 72 11 [1,4,10,0,7,2,0,6,8,3] [] [] t119711 = true := by
  decide +kernel
def t119710 : CertTree := (.dual 10001 [(1429,p 0x1120e60e728d24318818c2),(1428,p 0x78e730b1c318818c2)] [])
theorem t119710_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,0,6,8,3] [10] [] t119710 = true := by
  decide +kernel
def t119709 : CertTree := (.branch false t156812 [(2,t156813),(3,t156814),(8,t156815)])
theorem t119709_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,8,6,0,3] [] [] t119709 = true := by
  dsimp only [t119709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156812_ok,t156813_ok,t156814_ok,t156815_ok]
  decide +kernel
def t119708 : CertTree := (.branch false t156809 [(2,t156810),(6,t156811)])
theorem t119708_ok : checkTreeNode 11 72 11 [1,4,0,8,7,2,0,6,10,3] [] [] t119708 = true := by
  dsimp only [t119708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156809_ok,t156810_ok,t156811_ok]
  decide +kernel
def t119707 : CertTree := (.branch false t156806 [(2,t156807),(8,t156808)])
theorem t119707_ok : checkTreeNode 11 72 11 [1,4,0,8,7,2,10,6,0,3] [] [] t119707 = true := by
  dsimp only [t119707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156806_ok,t156807_ok,t156808_ok]
  decide +kernel
def t119706 : CertTree := (.conflictDup 0 3 3 5)
theorem t119706_ok : checkTreeNode 11 72 11 [1,4,10,8,7,2,0,6,0,3] [] [] t119706 = true := by
  decide +kernel
def t119705 : CertTree := (.dual 12 [(1,p 0x54a4a0a94730839441c834618830c2)] [])
theorem t119705_ok : checkTreeNode 11 72 11 [1,4,0,8,7,2,0,6,0,3] [10] [] t119705 = true := by
  decide +kernel
def t119704 : CertTree := (.conflictDup 0 3 8 10)
theorem t119704_ok : checkTreeNode 11 72 11 [1,4,8,0,7,2,0,6,10,3] [] [] t119704 = true := by
  decide +kernel
def t119703 : CertTree := (.conflictDup 1 3 5 7)
theorem t119703_ok : checkTreeNode 11 72 11 [1,4,8,0,7,2,10,6,0,3] [] [] t119703 = true := by
  decide +kernel
def t119702 : CertTree := (.branch false t156803 [(6,t156804),(8,t156805)])
theorem t119702_ok : checkTreeNode 11 72 11 [1,4,8,10,7,2,0,6,0,3] [] [] t119702 = true := by
  dsimp only [t119702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156803_ok,t156804_ok,t156805_ok]
  decide +kernel
def t119701 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t119701_ok : checkTreeNode 11 72 11 [1,4,8,0,7,2,0,6,0,3] [10] [] t119701 = true := by
  decide +kernel
def t119700 : CertTree := (.branch false t156800 [(2,t156801),(4,t156802)])
theorem t119700_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,8,6,9,3] [] [] t119700 = true := by
  dsimp only [t119700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156800_ok,t156801_ok,t156802_ok]
  decide +kernel
def t119699 : CertTree := (.branch false t156796 [(2,t156797),(3,t156798),(4,t156799)])
theorem t119699_ok : checkTreeNode 11 72 11 [1,4,0,0,0,2,6,9,7,3] [] [] t119699 = true := by
  dsimp only [t119699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156796_ok,t156797_ok,t156798_ok,t156799_ok]
  decide +kernel
def t119698 : CertTree := (.advance 4 6 t156795)
theorem t119698_ok : checkTreeNode 11 72 11 [1,4,0,0,9,2,6,0,7,3] [] [] t119698 = true := by
  dsimp only [t119698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156795_ok]
  decide +kernel
def t119697 : CertTree := (.branch false t156791 [(2,t156792),(4,t156793),(7,t156794)])
theorem t119697_ok : checkTreeNode 11 72 11 [1,4,0,9,0,2,6,0,7,3] [] [] t119697 = true := by
  dsimp only [t119697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156791_ok,t156792_ok,t156793_ok,t156794_ok]
  decide +kernel
def t119696 : CertTree := (.branch false t156787 [(3,t156788),(4,t156789),(7,t156790)])
theorem t119696_ok : checkTreeNode 11 72 11 [1,4,9,0,0,2,6,0,7,3] [] [] t119696 = true := by
  dsimp only [t119696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156787_ok,t156788_ok,t156789_ok,t156790_ok]
  decide +kernel
def t119695 : CertTree := (.conflictDup 4 6 8 10)
theorem t119695_ok : checkTreeNode 11 72 11 [1,4,0,0,10,2,6,7,9,3] [] [] t119695 = true := by
  decide +kernel
def t119694 : CertTree := (.branch false t156784 [(2,t156785),(4,t156786)])
theorem t119694_ok : checkTreeNode 11 72 11 [1,4,0,10,0,2,6,7,9,3] [] [] t119694 = true := by
  dsimp only [t119694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156784_ok,t156785_ok,t156786_ok]
  decide +kernel
def t119693 : CertTree := (.conflictDup 0 3 5 8)
theorem t119693_ok : checkTreeNode 11 72 11 [1,4,10,0,0,2,6,7,9,3] [] [] t119693 = true := by
  decide +kernel
def t119692 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t119692_ok : checkTreeNode 11 72 11 [1,4,0,0,0,2,6,7,9,3] [10] [] t119692 = true := by
  decide +kernel
def t119691 : CertTree := (.conflictDup 6 8 8 10)
theorem t119691_ok : checkTreeNode 11 72 11 [1,4,0,0,9,2,6,7,10,3] [] [] t119691 = true := by
  decide +kernel
def t119690 : CertTree := (.advance 4 6 t156783)
theorem t119690_ok : checkTreeNode 11 72 11 [1,4,0,10,9,2,6,7,0,3] [] [] t119690 = true := by
  dsimp only [t119690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156783_ok]
  decide +kernel
def t119689 : CertTree := (.conflictDup 0 3 5 8)
theorem t119689_ok : checkTreeNode 11 72 11 [1,4,10,0,9,2,6,7,0,3] [] [] t119689 = true := by
  decide +kernel
def t119688 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t119688_ok : checkTreeNode 11 72 11 [1,4,0,0,9,2,6,7,0,3] [10] [] t119688 = true := by
  decide +kernel
def t119687 : CertTree := (.conflictDup 6 8 8 10)
theorem t119687_ok : checkTreeNode 11 72 11 [1,4,0,9,0,2,6,7,10,3] [] [] t119687 = true := by
  decide +kernel
def t119686 : CertTree := (.branch false t156780 [(2,t156781),(8,t156782)])
theorem t119686_ok : checkTreeNode 11 72 11 [1,4,0,9,10,2,6,7,0,3] [] [] t119686 = true := by
  dsimp only [t119686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156780_ok,t156781_ok,t156782_ok]
  decide +kernel
def t119685 : CertTree := (.conflictDup 0 3 5 8)
theorem t119685_ok : checkTreeNode 11 72 11 [1,4,10,9,0,2,6,7,0,3] [] [] t119685 = true := by
  decide +kernel
def t119684 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t119684_ok : checkTreeNode 11 72 11 [1,4,0,9,0,2,6,7,0,3] [10] [] t119684 = true := by
  decide +kernel
def t119683 : CertTree := (.branch false t156776 [(2,t156777),(3,t156778),(7,t156779)])
theorem t119683_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,6,0,10,3] [] [] t119683 = true := by
  dsimp only [t119683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156776_ok,t156777_ok,t156778_ok,t156779_ok]
  decide +kernel
def t119682 : CertTree := (.branch false t156772 [(2,t156773),(3,t156774),(8,t156775)])
theorem t119682_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,6,10,0,3] [] [] t119682 = true := by
  dsimp only [t119682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156772_ok,t156773_ok,t156774_ok,t156775_ok]
  decide +kernel
def t119681 : CertTree := (.branch false t156768 [(2,t156769),(7,t156770),(8,t156771)])
theorem t119681_ok : checkTreeNode 11 72 11 [1,4,0,10,7,2,6,0,0,3] [] [] t119681 = true := by
  dsimp only [t119681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156768_ok,t156769_ok,t156770_ok,t156771_ok]
  decide +kernel
def t119680 : CertTree := (.conflictDup 0 3 4 7)
theorem t119680_ok : checkTreeNode 11 72 11 [1,4,10,0,7,2,6,0,0,3] [] [] t119680 = true := by
  decide +kernel
def t119679 : CertTree := (.dual 9998 [(571,p 0xaaa520e290614828f34618830c2),(858,p 0xa94840d1c318818c2),(285,p 0x1521080e18c4),(286,p 0x264210)] [])
theorem t119679_ok : checkTreeNode 11 72 11 [1,4,0,0,7,2,6,0,0,3] [10] [] t119679 = true := by
  decide +kernel
def t119678 : CertTree := (.branch false t156765 [(2,t156766),(4,t156767)])
theorem t119678_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,6,10,9,3] [] [] t119678 = true := by
  dsimp only [t119678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156765_ok,t156766_ok,t156767_ok]
  decide +kernel
def t119677 : CertTree := (.conflictDup 4 6 8 10)
theorem t119677_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,6,0,9,3] [] [] t119677 = true := by
  decide +kernel
def t119676 : CertTree := (.branch false t156762 [(4,t156763),(7,t156764)])
theorem t119676_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,6,0,9,3] [] [] t119676 = true := by
  dsimp only [t119676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156762_ok,t156763_ok,t156764_ok]
  decide +kernel
def t119675 : CertTree := (.dual 10002 [(1429,p 0x2a4a0e21061e314824418820c2),(1428,p 0x10840629418c6)] [])
theorem t119675_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,6,0,9,3] [10] [] t119675 = true := by
  decide +kernel
def t119674 : CertTree := (.branch false t156759 [(2,t156760),(4,t156761)])
theorem t119674_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,6,9,10,3] [] [] t119674 = true := by
  dsimp only [t119674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156759_ok,t156760_ok,t156761_ok]
  decide +kernel
def t119673 : CertTree := (.conflictDup 3 5 5 8)
theorem t119673_ok : checkTreeNode 11 72 11 [1,4,0,7,10,2,6,9,0,3] [] [] t119673 = true := by
  decide +kernel
def t119672 : CertTree := (.conflictDup 0 3 6 8)
theorem t119672_ok : checkTreeNode 11 72 11 [1,4,10,7,0,2,6,9,0,3] [] [] t119672 = true := by
  decide +kernel
def t119671 : CertTree := (.dual 9999 [(667,p 0x54a4a0524e25261e39482c518820c2),(666,p 0x2a525029271e39482c418820c2),(1334,p 0x4a52)] [])
theorem t119671_ok : checkTreeNode 11 72 11 [1,4,0,7,0,2,6,9,0,3] [10] [] t119671 = true := by
  decide +kernel
def t119670 : CertTree := (.advance 4 6 t156758)
theorem t119670_ok : checkTreeNode 11 72 11 [1,4,0,7,9,2,6,0,10,3] [] [] t119670 = true := by
  dsimp only [t119670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156758_ok]
  decide +kernel
def t119669 : CertTree := (.conflictDup 3 5 6 8)
theorem t119669_ok : checkTreeNode 11 72 11 [1,4,0,7,9,2,6,10,0,3] [] [] t119669 = true := by
  decide +kernel
def t119668 : CertTree := (.conflictDup 2 4 4 7)
theorem t119668_ok : checkTreeNode 11 72 11 [1,4,10,7,9,2,6,0,0,3] [] [] t119668 = true := by
  decide +kernel
def t119667 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t119667_ok : checkTreeNode 11 72 11 [1,4,0,7,9,2,6,0,0,3] [10] [] t119667 = true := by
  decide +kernel
def t119666 : CertTree := (.conflictDup 1 3 8 10)
theorem t119666_ok : checkTreeNode 11 72 11 [1,4,9,7,0,2,6,0,10,3] [] [] t119666 = true := by
  decide +kernel
def t119665 : CertTree := (.conflictDup 2 4 6 8)
theorem t119665_ok : checkTreeNode 11 72 11 [1,4,9,7,0,2,6,10,0,3] [] [] t119665 = true := by
  decide +kernel
def t119664 : CertTree := (.dual 10004 [(313,p 0x555290714830a4144208),(1249,p 0x1544841c420c),(2188,p 0x2a4210)] [])
theorem t119664_ok : checkTreeNode 11 72 11 [1,4,9,7,10,2,6,0,0,3] [] [] t119664 = true := by
  decide +kernel
def t119663 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t119663_ok : checkTreeNode 11 72 11 [1,4,9,7,0,2,6,0,0,3] [10] [] t119663 = true := by
  decide +kernel
def t119662 : CertTree := (.dual 2 [(1,p 0x6922106)] [])
theorem t119662_ok : checkTreeNode 11 72 11 [1,4,7,0,0,2,6,9,10,3] [] [] t119662 = true := by
  decide +kernel
def t119661 : CertTree := (.conflictDup 0 3 4 6)
theorem t119661_ok : checkTreeNode 11 72 11 [1,4,7,0,10,2,6,9,0,3] [] [] t119661 = true := by
  decide +kernel
def t119660 : CertTree := (.conflictDup 2 4 5 8)
theorem t119660_ok : checkTreeNode 11 72 11 [1,4,7,10,0,2,6,9,0,3] [] [] t119660 = true := by
  decide +kernel
def t119659 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t119659_ok : checkTreeNode 11 72 11 [1,4,7,0,0,2,6,9,0,3] [10] [] t119659 = true := by
  decide +kernel
def t119658 : CertTree := (.advance 1 3 t156757)
theorem t119658_ok : checkTreeNode 11 72 11 [1,4,7,9,0,2,6,0,10,3] [] [] t119658 = true := by
  dsimp only [t119658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156757_ok]
  decide +kernel
def t119657 : CertTree := (.conflictDup 2 4 6 8)
theorem t119657_ok : checkTreeNode 11 72 11 [1,4,7,9,0,2,6,10,0,3] [] [] t119657 = true := by
  decide +kernel
def t119656 : CertTree := (.conflictDup 0 3 4 6)
theorem t119656_ok : checkTreeNode 11 72 11 [1,4,7,9,10,2,6,0,0,3] [] [] t119656 = true := by
  decide +kernel
def t119655 : CertTree := (.dual 9999 [(667,p 0x2aa94838941878e520528c2944),(666,p 0x1554a41c420c3c72902946),(1334,p 0x4a52)] [])
theorem t119655_ok : checkTreeNode 11 72 11 [1,4,7,9,0,2,6,0,0,3] [10] [] t119655 = true := by
  decide +kernel
def t81238 : CertTree := (.advance 8 10 t119720)
theorem t81238_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,9,6,7,3] [] [] t81238 = true := by
  dsimp only [t81238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119720_ok]
  decide +kernel
def t81237 : CertTree := (.advance 8 10 t119719)
theorem t81237_ok : checkTreeNode 11 72 10 [1,4,0,8,9,2,0,6,7,3] [] [] t81237 = true := by
  dsimp only [t81237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119719_ok]
  decide +kernel
def t81236 : CertTree := (.conflictDup 1 3 7 9)
theorem t81236_ok : checkTreeNode 11 72 10 [1,4,9,8,0,2,0,6,7,3] [] [] t81236 = true := by
  decide +kernel
def t81235 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81235_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,0,6,7,3] [9] [] t81235 = true := by
  decide +kernel
def t81234 : CertTree := (.advance 4 6 t119718)
theorem t81234_ok : checkTreeNode 11 72 10 [1,4,0,0,8,2,7,6,0,3] [] [] t81234 = true := by
  dsimp only [t81234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119718_ok]
  decide +kernel
def t81233 : CertTree := (.branch false t119714 [(2,t119715),(4,t119716),(8,t119717)])
theorem t81233_ok : checkTreeNode 11 72 10 [1,4,0,8,0,2,7,6,0,3] [] [] t81233 = true := by
  dsimp only [t81233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119714_ok,t119715_ok,t119716_ok,t119717_ok]
  decide +kernel
def t81232 : CertTree := (.branch false t119710 [(2,t119711),(3,t119712),(6,t119713)])
theorem t81232_ok : checkTreeNode 11 72 10 [1,4,0,0,7,2,0,6,8,3] [] [] t81232 = true := by
  dsimp only [t81232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119710_ok,t119711_ok,t119712_ok,t119713_ok]
  decide +kernel
def t81231 : CertTree := (.advance 5 7 t119709)
theorem t81231_ok : checkTreeNode 11 72 10 [1,4,0,0,7,2,8,6,0,3] [] [] t81231 = true := by
  dsimp only [t81231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119709_ok]
  decide +kernel
def t81230 : CertTree := (.branch false t119705 [(2,t119706),(6,t119707),(8,t119708)])
theorem t81230_ok : checkTreeNode 11 72 10 [1,4,0,8,7,2,0,6,0,3] [] [] t81230 = true := by
  dsimp only [t81230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119705_ok,t119706_ok,t119707_ok,t119708_ok]
  decide +kernel
def t81229 : CertTree := (.branch false t119701 [(3,t119702),(6,t119703),(8,t119704)])
theorem t81229_ok : checkTreeNode 11 72 10 [1,4,8,0,7,2,0,6,0,3] [] [] t81229 = true := by
  dsimp only [t81229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119701_ok,t119702_ok,t119703_ok,t119704_ok]
  decide +kernel
def t81228 : CertTree := (.conflictDup 5 7 8 10)
theorem t81228_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,9,6,8,3] [] [] t81228 = true := by
  decide +kernel
def t81227 : CertTree := (.conflictDup 4 6 8 10)
theorem t81227_ok : checkTreeNode 11 72 10 [1,4,0,7,9,2,0,6,8,3] [] [] t81227 = true := by
  decide +kernel
def t81226 : CertTree := (.conflictDup 0 3 7 9)
theorem t81226_ok : checkTreeNode 11 72 10 [1,4,9,7,0,2,0,6,8,3] [] [] t81226 = true := by
  decide +kernel
def t81225 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81225_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,0,6,8,3] [9] [] t81225 = true := by
  decide +kernel
def t81224 : CertTree := (.advance 5 7 t119700)
theorem t81224_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,8,6,9,3] [] [] t81224 = true := by
  dsimp only [t81224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119700_ok]
  decide +kernel
def t81223 : CertTree := (.conflictDup 3 5 5 8)
theorem t81223_ok : checkTreeNode 11 72 10 [1,4,0,7,9,2,8,6,0,3] [] [] t81223 = true := by
  decide +kernel
def t81222 : CertTree := (.conflictDup 0 3 6 8)
theorem t81222_ok : checkTreeNode 11 72 10 [1,4,9,7,0,2,8,6,0,3] [] [] t81222 = true := by
  decide +kernel
def t81221 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81221_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,8,6,0,3] [9] [] t81221 = true := by
  decide +kernel
def t81220 : CertTree := (.conflictDup 3 5 7 9)
theorem t81220_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,0,6,9,3] [] [] t81220 = true := by
  decide +kernel
def t81219 : CertTree := (.conflictDup 3 5 6 8)
theorem t81219_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,9,6,0,3] [] [] t81219 = true := by
  decide +kernel
def t81218 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca),(1,p 0x4a52)] [])
theorem t81218_ok : checkTreeNode 11 72 10 [1,4,9,7,8,2,0,6,0,3] [] [] t81218 = true := by
  decide +kernel
def t81217 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t81217_ok : checkTreeNode 11 72 10 [1,4,0,7,8,2,0,6,0,3] [9] [] t81217 = true := by
  decide +kernel
def t81216 : CertTree := (.conflictDup 1 3 8 10)
theorem t81216_ok : checkTreeNode 11 72 10 [1,4,8,7,0,2,0,6,9,3] [] [] t81216 = true := by
  decide +kernel
def t81215 : CertTree := (.conflictDup 2 4 6 8)
theorem t81215_ok : checkTreeNode 11 72 10 [1,4,8,7,0,2,9,6,0,3] [] [] t81215 = true := by
  decide +kernel
def t81214 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t81214_ok : checkTreeNode 11 72 10 [1,4,8,7,9,2,0,6,0,3] [] [] t81214 = true := by
  decide +kernel
def t81213 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81213_ok : checkTreeNode 11 72 10 [1,4,8,7,0,2,0,6,0,3] [9] [] t81213 = true := by
  decide +kernel
def t81212 : CertTree := (.conflictDup 0 3 8 10)
theorem t81212_ok : checkTreeNode 11 72 10 [1,4,7,0,0,2,8,6,9,3] [] [] t81212 = true := by
  decide +kernel
def t81211 : CertTree := (.conflictDup 1 3 4 6)
theorem t81211_ok : checkTreeNode 11 72 10 [1,4,7,0,9,2,8,6,0,3] [] [] t81211 = true := by
  decide +kernel
def t81210 : CertTree := (.conflictDup 2 4 5 8)
theorem t81210_ok : checkTreeNode 11 72 10 [1,4,7,9,0,2,8,6,0,3] [] [] t81210 = true := by
  decide +kernel
def t81209 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t81209_ok : checkTreeNode 11 72 10 [1,4,7,0,0,2,8,6,0,3] [9] [] t81209 = true := by
  decide +kernel
def t81208 : CertTree := (.conflictDup 0 3 8 10)
theorem t81208_ok : checkTreeNode 11 72 10 [1,4,7,0,8,2,0,6,9,3] [] [] t81208 = true := by
  decide +kernel
def t81207 : CertTree := (.conflictDup 1 3 5 7)
theorem t81207_ok : checkTreeNode 11 72 10 [1,4,7,0,8,2,9,6,0,3] [] [] t81207 = true := by
  decide +kernel
def t81206 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca),(1,p 0x4a52)] [])
theorem t81206_ok : checkTreeNode 11 72 10 [1,4,7,9,8,2,0,6,0,3] [] [] t81206 = true := by
  decide +kernel
def t81205 : CertTree := (.dual 9998 [(714,p 0x54a4a0a94730839478c41852082902),(2143,p 0x14948739c2108)] [])
theorem t81205_ok : checkTreeNode 11 72 10 [1,4,7,0,8,2,0,6,0,3] [9] [] t81205 = true := by
  decide +kernel
def t81204 : CertTree := (.conflictDup 0 3 8 10)
theorem t81204_ok : checkTreeNode 11 72 10 [1,4,7,8,0,2,0,6,9,3] [] [] t81204 = true := by
  decide +kernel
def t81203 : CertTree := (.conflictDup 2 4 6 8)
theorem t81203_ok : checkTreeNode 11 72 10 [1,4,7,8,0,2,9,6,0,3] [] [] t81203 = true := by
  decide +kernel
def t81202 : CertTree := (.conflictDup 1 3 4 6)
theorem t81202_ok : checkTreeNode 11 72 10 [1,4,7,8,9,2,0,6,0,3] [] [] t81202 = true := by
  decide +kernel
def t81201 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t81201_ok : checkTreeNode 11 72 10 [1,4,7,8,0,2,0,6,0,3] [9] [] t81201 = true := by
  decide +kernel
def t81200 : CertTree := (.advance 8 10 t119699)
theorem t81200_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,6,9,7,3] [] [] t81200 = true := by
  dsimp only [t81200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119699_ok]
  decide +kernel
def t81199 : CertTree := (.advance 8 10 t119698)
theorem t81199_ok : checkTreeNode 11 72 10 [1,4,0,0,9,2,6,0,7,3] [] [] t81199 = true := by
  dsimp only [t81199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119698_ok]
  decide +kernel
def t81198 : CertTree := (.advance 8 10 t119697)
theorem t81198_ok : checkTreeNode 11 72 10 [1,4,0,9,0,2,6,0,7,3] [] [] t81198 = true := by
  dsimp only [t81198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119697_ok]
  decide +kernel
def t81197 : CertTree := (.advance 8 10 t119696)
theorem t81197_ok : checkTreeNode 11 72 10 [1,4,9,0,0,2,6,0,7,3] [] [] t81197 = true := by
  dsimp only [t81197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119696_ok]
  decide +kernel
def t81196 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t81196_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,6,0,7,3] [9] [] t81196 = true := by
  decide +kernel
def t81195 : CertTree := (.branch false t119692 [(2,t119693),(3,t119694),(4,t119695)])
theorem t81195_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,6,7,9,3] [] [] t81195 = true := by
  dsimp only [t81195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119692_ok,t119693_ok,t119694_ok,t119695_ok]
  decide +kernel
def t81194 : CertTree := (.branch false t119688 [(2,t119689),(3,t119690),(8,t119691)])
theorem t81194_ok : checkTreeNode 11 72 10 [1,4,0,0,9,2,6,7,0,3] [] [] t81194 = true := by
  dsimp only [t81194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119688_ok,t119689_ok,t119690_ok,t119691_ok]
  decide +kernel
def t81193 : CertTree := (.branch false t119684 [(2,t119685),(4,t119686),(8,t119687)])
theorem t81193_ok : checkTreeNode 11 72 10 [1,4,0,9,0,2,6,7,0,3] [] [] t81193 = true := by
  dsimp only [t81193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119684_ok,t119685_ok,t119686_ok,t119687_ok]
  decide +kernel
def t81192 : CertTree := (.conflictDup 1 3 6 8)
theorem t81192_ok : checkTreeNode 11 72 10 [1,4,9,0,0,2,6,7,0,3] [] [] t81192 = true := by
  decide +kernel
def t81191 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t81191_ok : checkTreeNode 11 72 10 [1,4,0,0,0,2,6,7,0,3] [9] [] t81191 = true := by
  decide +kernel
def t81190 : CertTree := (.branch false t119679 [(2,t119680),(3,t119681),(7,t119682),(8,t119683)])
theorem t81190_ok : checkTreeNode 11 72 10 [1,4,0,0,7,2,6,0,0,3] [] [] t81190 = true := by
  dsimp only [t81190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119679_ok,t119680_ok,t119681_ok,t119682_ok,t119683_ok]
  decide +kernel
def t81189 : CertTree := (.branch false t119675 [(2,t119676),(4,t119677),(7,t119678)])
theorem t81189_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,6,0,9,3] [] [] t81189 = true := by
  dsimp only [t81189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119675_ok,t119676_ok,t119677_ok,t119678_ok]
  decide +kernel
def t81188 : CertTree := (.branch false t119671 [(2,t119672),(4,t119673),(8,t119674)])
theorem t81188_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,6,9,0,3] [] [] t81188 = true := by
  dsimp only [t81188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119671_ok,t119672_ok,t119673_ok,t119674_ok]
  decide +kernel
def t81187 : CertTree := (.branch false t119667 [(2,t119668),(7,t119669),(8,t119670)])
theorem t81187_ok : checkTreeNode 11 72 10 [1,4,0,7,9,2,6,0,0,3] [] [] t81187 = true := by
  dsimp only [t81187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119667_ok,t119668_ok,t119669_ok,t119670_ok]
  decide +kernel
def t81186 : CertTree := (.branch false t119663 [(4,t119664),(7,t119665),(8,t119666)])
theorem t81186_ok : checkTreeNode 11 72 10 [1,4,9,7,0,2,6,0,0,3] [] [] t81186 = true := by
  dsimp only [t81186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119663_ok,t119664_ok,t119665_ok,t119666_ok]
  decide +kernel
def t81185 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t81185_ok : checkTreeNode 11 72 10 [1,4,0,7,0,2,6,0,0,3] [9] [] t81185 = true := by
  decide +kernel
def t81184 : CertTree := (.conflictDup 0 3 8 10)
theorem t81184_ok : checkTreeNode 11 72 10 [1,4,7,0,0,2,6,0,9,3] [] [] t81184 = true := by
  decide +kernel
def t81183 : CertTree := (.branch false t119659 [(3,t119660),(4,t119661),(8,t119662)])
theorem t81183_ok : checkTreeNode 11 72 10 [1,4,7,0,0,2,6,9,0,3] [] [] t81183 = true := by
  dsimp only [t81183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119659_ok,t119660_ok,t119661_ok,t119662_ok]
  decide +kernel
def t81182 : CertTree := (.conflictDup 1 3 4 6)
theorem t81182_ok : checkTreeNode 11 72 10 [1,4,7,0,9,2,6,0,0,3] [] [] t81182 = true := by
  decide +kernel
def t81181 : CertTree := (.branch false t119655 [(4,t119656),(7,t119657),(8,t119658)])
theorem t81181_ok : checkTreeNode 11 72 10 [1,4,7,9,0,2,6,0,0,3] [] [] t81181 = true := by
  dsimp only [t81181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119655_ok,t119656_ok,t119657_ok,t119658_ok]
  decide +kernel
def t81180 : CertTree := (.dual 10005 [(556,p 0xaaa520e29062278e41862082102),(1111,p 0x553210710830f24420c2104)] [])
theorem t81180_ok : checkTreeNode 11 72 10 [1,4,7,0,0,2,6,0,0,3] [9] [] t81180 = true := by
  decide +kernel
def t47441 : CertTree := (.conflictDup 5 7 8 10)
theorem t47441_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,8,6,7,3] [] [] t47441 = true := by
  decide +kernel
def t47440 : CertTree := (.conflictDup 4 6 8 10)
theorem t47440_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,0,6,7,3] [] [] t47440 = true := by
  decide +kernel
def t47439 : CertTree := (.branch false t81235 [(2,t81236),(4,t81237),(6,t81238)])
theorem t47439_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,0,6,7,3] [] [] t47439 = true := by
  dsimp only [t47439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81235_ok,t81236_ok,t81237_ok,t81238_ok]
  decide +kernel
def t47438 : CertTree := (.conflictDup 0 3 7 9)
theorem t47438_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,0,6,7,3] [] [] t47438 = true := by
  decide +kernel
def t47437 : CertTree := (.dual 10002 [(286,p 0x2a51cc3cd24418820c2),(1143,p 0x1e39cc34b1c318818c2),(1142,p 0x1e39cc3491c318818c2),(1429,p 0x3c739869218c6)] [])
theorem t47437_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,0,6,7,3] [8] [] t47437 = true := by
  decide +kernel
def t47436 : CertTree := (.dual 6 [(1,p 0x44d24418820c2)] [])
theorem t47436_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,7,6,8,3] [] [] t47436 = true := by
  decide +kernel
def t47435 : CertTree := (.advance 5 7 t81234)
theorem t47435_ok : checkTreeNode 11 72 9 [1,4,0,0,8,2,7,6,0,3] [] [] t47435 = true := by
  dsimp only [t47435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81234_ok]
  decide +kernel
def t47434 : CertTree := (.advance 5 7 t81233)
theorem t47434_ok : checkTreeNode 11 72 9 [1,4,0,8,0,2,7,6,0,3] [] [] t47434 = true := by
  dsimp only [t47434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81233_ok]
  decide +kernel
def t47433 : CertTree := (.conflictDup 0 3 6 8)
theorem t47433_ok : checkTreeNode 11 72 9 [1,4,8,0,0,2,7,6,0,3] [] [] t47433 = true := by
  decide +kernel
def t47432 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t47432_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,7,6,0,3] [8] [] t47432 = true := by
  decide +kernel
def t47431 : CertTree := (.advance 4 6 t81232)
theorem t47431_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,0,6,8,3] [] [] t47431 = true := by
  dsimp only [t47431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81232_ok]
  decide +kernel
def t47430 : CertTree := (.advance 4 6 t81231)
theorem t47430_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,8,6,0,3] [] [] t47430 = true := by
  dsimp only [t47430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81231_ok]
  decide +kernel
def t47429 : CertTree := (.advance 4 6 t81230)
theorem t47429_ok : checkTreeNode 11 72 9 [1,4,0,8,7,2,0,6,0,3] [] [] t47429 = true := by
  dsimp only [t47429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81230_ok]
  decide +kernel
def t47428 : CertTree := (.advance 4 6 t81229)
theorem t47428_ok : checkTreeNode 11 72 9 [1,4,8,0,7,2,0,6,0,3] [] [] t47428 = true := by
  dsimp only [t47428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81229_ok]
  decide +kernel
def t47427 : CertTree := (.dual 10005 [(556,p 0xa94941528e614728f34618830c2),(555,p 0xa94940f1ce60e728d1c318818c2),(556,p 0x54a4a078e730b1c318818c2)] [])
theorem t47427_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,0,6,0,3] [8] [] t47427 = true := by
  decide +kernel
def t47426 : CertTree := (.branch false t81225 [(2,t81226),(4,t81227),(6,t81228)])
theorem t47426_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,6,8,3] [] [] t47426 = true := by
  dsimp only [t47426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81225_ok,t81226_ok,t81227_ok,t81228_ok]
  decide +kernel
def t47425 : CertTree := (.branch false t81221 [(2,t81222),(4,t81223),(8,t81224)])
theorem t47425_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,8,6,0,3] [] [] t47425 = true := by
  dsimp only [t47425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81221_ok,t81222_ok,t81223_ok,t81224_ok]
  decide +kernel
def t47424 : CertTree := (.branch false t81217 [(2,t81218),(6,t81219),(8,t81220)])
theorem t47424_ok : checkTreeNode 11 72 9 [1,4,0,7,8,2,0,6,0,3] [] [] t47424 = true := by
  dsimp only [t47424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81217_ok,t81218_ok,t81219_ok,t81220_ok]
  decide +kernel
def t47423 : CertTree := (.branch false t81213 [(4,t81214),(6,t81215),(8,t81216)])
theorem t47423_ok : checkTreeNode 11 72 9 [1,4,8,7,0,2,0,6,0,3] [] [] t47423 = true := by
  dsimp only [t47423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81213_ok,t81214_ok,t81215_ok,t81216_ok]
  decide +kernel
def t47422 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t47422_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,0,6,0,3] [8] [] t47422 = true := by
  decide +kernel
def t47421 : CertTree := (.conflictDup 1 3 8 10)
theorem t47421_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,6,8,3] [] [] t47421 = true := by
  decide +kernel
def t47420 : CertTree := (.branch false t81209 [(3,t81210),(4,t81211),(8,t81212)])
theorem t47420_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,8,6,0,3] [] [] t47420 = true := by
  dsimp only [t47420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81209_ok,t81210_ok,t81211_ok,t81212_ok]
  decide +kernel
def t47419 : CertTree := (.branch false t81205 [(3,t81206),(6,t81207),(8,t81208)])
theorem t47419_ok : checkTreeNode 11 72 9 [1,4,7,0,8,2,0,6,0,3] [] [] t47419 = true := by
  dsimp only [t47419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81205_ok,t81206_ok,t81207_ok,t81208_ok]
  decide +kernel
def t47418 : CertTree := (.branch false t81201 [(4,t81202),(6,t81203),(8,t81204)])
theorem t47418_ok : checkTreeNode 11 72 9 [1,4,7,8,0,2,0,6,0,3] [] [] t47418 = true := by
  dsimp only [t47418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81201_ok,t81202_ok,t81203_ok,t81204_ok]
  decide +kernel
def t47417 : CertTree := (.dual 8 [(1,p 0xa94941520e61e68a41842082102),(1,p 0x52521ce71a2108)] [])
theorem t47417_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,0,6,0,3] [8] [] t47417 = true := by
  decide +kernel
def t47416 : CertTree := (.branch false t81196 [(2,t81197),(3,t81198),(4,t81199),(7,t81200)])
theorem t47416_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,6,0,7,3] [] [] t47416 = true := by
  dsimp only [t47416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81196_ok,t81197_ok,t81198_ok,t81199_ok,t81200_ok]
  decide +kernel
def t47415 : CertTree := (.branch false t81191 [(2,t81192),(3,t81193),(4,t81194),(8,t81195)])
theorem t47415_ok : checkTreeNode 11 72 9 [1,4,0,0,0,2,6,7,0,3] [] [] t47415 = true := by
  dsimp only [t47415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81191_ok,t81192_ok,t81193_ok,t81194_ok,t81195_ok]
  decide +kernel
def t47414 : CertTree := (.advance 4 6 t81190)
theorem t47414_ok : checkTreeNode 11 72 9 [1,4,0,0,7,2,6,0,0,3] [] [] t47414 = true := by
  dsimp only [t47414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81190_ok]
  decide +kernel
def t47413 : CertTree := (.branch false t81185 [(2,t81186),(4,t81187),(7,t81188),(8,t81189)])
theorem t47413_ok : checkTreeNode 11 72 9 [1,4,0,7,0,2,6,0,0,3] [] [] t47413 = true := by
  dsimp only [t47413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81185_ok,t81186_ok,t81187_ok,t81188_ok,t81189_ok]
  decide +kernel
def t47412 : CertTree := (.branch false t81180 [(3,t81181),(4,t81182),(7,t81183),(8,t81184)])
theorem t47412_ok : checkTreeNode 11 72 9 [1,4,7,0,0,2,6,0,0,3] [] [] t47412 = true := by
  dsimp only [t47412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81180_ok,t81181_ok,t81182_ok,t81183_ok,t81184_ok]
  decide +kernel
def t23792 : CertTree := (.branch false t47437 [(2,t47438),(3,t47439),(4,t47440),(6,t47441)])
theorem t23792_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,6,7,3] [] [] t23792 = true := by
  dsimp only [t23792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47437_ok,t47438_ok,t47439_ok,t47440_ok,t47441_ok]
  decide +kernel
def t23791 : CertTree := (.branch false t47432 [(2,t47433),(3,t47434),(4,t47435),(8,t47436)])
theorem t23791_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,7,6,0,3] [] [] t23791 = true := by
  dsimp only [t23791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47432_ok,t47433_ok,t47434_ok,t47435_ok,t47436_ok]
  decide +kernel
def t23790 : CertTree := (.branch false t47427 [(2,t47428),(3,t47429),(6,t47430),(8,t47431)])
theorem t23790_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,0,6,0,3] [] [] t23790 = true := by
  dsimp only [t23790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47427_ok,t47428_ok,t47429_ok,t47430_ok,t47431_ok]
  decide +kernel
def t23789 : CertTree := (.branch false t47422 [(2,t47423),(4,t47424),(6,t47425),(8,t47426)])
theorem t23789_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,0,6,0,3] [] [] t23789 = true := by
  dsimp only [t23789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47422_ok,t47423_ok,t47424_ok,t47425_ok,t47426_ok]
  decide +kernel
def t23788 : CertTree := (.branch false t47417 [(3,t47418),(4,t47419),(6,t47420),(8,t47421)])
theorem t23788_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,0,6,0,3] [] [] t23788 = true := by
  dsimp only [t23788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47417_ok,t47418_ok,t47419_ok,t47420_ok,t47421_ok]
  decide +kernel
def t23787 : CertTree := (.dual 9 [(1,p 0x1529282641cc3cd24418820c2),(1,p 0x1529282239cc34d1c318818c2)] [])
theorem t23787_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,0,6,0,3] [7] [] t23787 = true := by
  decide +kernel
def t23786 : CertTree := (.advance 5 7 t47416)
theorem t23786_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,6,0,7,3] [] [] t23786 = true := by
  dsimp only [t23786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47416_ok]
  decide +kernel
def t23785 : CertTree := (.advance 5 7 t47415)
theorem t23785_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,6,7,0,3] [] [] t23785 = true := by
  dsimp only [t23785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47415_ok]
  decide +kernel
def t23784 : CertTree := (.advance 5 7 t47414)
theorem t23784_ok : checkTreeNode 11 72 8 [1,4,0,0,7,2,6,0,0,3] [] [] t23784 = true := by
  dsimp only [t23784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47414_ok]
  decide +kernel
def t23783 : CertTree := (.advance 5 7 t47413)
theorem t23783_ok : checkTreeNode 11 72 8 [1,4,0,7,0,2,6,0,0,3] [] [] t23783 = true := by
  dsimp only [t23783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47413_ok]
  decide +kernel
def t23782 : CertTree := (.advance 5 7 t47412)
theorem t23782_ok : checkTreeNode 11 72 8 [1,4,7,0,0,2,6,0,0,3] [] [] t23782 = true := by
  dsimp only [t23782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47412_ok]
  decide +kernel
def t23781 : CertTree := (.dual 8 [(1,p 0x1554a41c420c3cd2c418820c2),(1,p 0x54842069218c6)] [])
theorem t23781_ok : checkTreeNode 11 72 8 [1,4,0,0,0,2,6,0,0,3] [7] [] t23781 = true := by
  decide +kernel
def t9354 : CertTree := (.branch false t23787 [(2,t23788),(3,t23789),(4,t23790),(6,t23791),(8,t23792)])
theorem t9354_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,0,6,0,3] [] [] t9354 = true := by
  dsimp only [t9354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23787_ok,t23788_ok,t23789_ok,t23790_ok,t23791_ok,t23792_ok]
  decide +kernel
def t9353 : CertTree := (.branch false t23781 [(2,t23782),(3,t23783),(4,t23784),(7,t23785),(8,t23786)])
theorem t9353_ok : checkTreeNode 11 72 7 [1,4,0,0,0,2,6,0,0,3] [] [] t9353 = true := by
  dsimp only [t9353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23781_ok,t23782_ok,t23783_ok,t23784_ok,t23785_ok,t23786_ok]
  decide +kernel
end Pure11L72
