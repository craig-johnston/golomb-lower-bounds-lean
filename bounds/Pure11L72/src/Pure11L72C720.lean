import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228959 : CertTree := (.conflictDup 0 3 6 9)
theorem t228959_ok : checkTreeNode 11 72 17 [1,9,14,8,4,7,6,16,2,3] [15] [] t228959 = true := by
  decide +kernel
def t228958 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228958_ok : checkTreeNode 11 72 17 [1,9,14,8,4,7,6,0,2,3] [16,15] [] t228958 = true := by
  decide +kernel
def t228957 : CertTree := (.conflictDup 4 7 7 9)
theorem t228957_ok : checkTreeNode 11 72 17 [1,9,13,7,4,8,6,16,2,3] [15] [] t228957 = true := by
  decide +kernel
def t228956 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228956_ok : checkTreeNode 11 72 17 [1,9,13,7,4,8,6,0,2,3] [16,15] [] t228956 = true := by
  decide +kernel
def t226699 : CertTree := (.conflictDup 4 7 7 9)
theorem t226699_ok : checkTreeNode 11 72 16 [1,9,14,8,4,7,6,15,2,3] [] [] t226699 = true := by
  decide +kernel
def t226698 : CertTree := (.branch false t228958 [(7,t228959)])
theorem t226698_ok : checkTreeNode 11 72 16 [1,9,14,8,4,7,6,0,2,3] [15] [] t226698 = true := by
  dsimp only [t226698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228958_ok,t228959_ok]
  decide +kernel
def t226697 : CertTree := (.conflictDup 4 7 7 9)
theorem t226697_ok : checkTreeNode 11 72 16 [1,9,0,8,4,7,6,15,2,3] [14] [] t226697 = true := by
  decide +kernel
def t226696 : CertTree := (.conflictDup 0 3 3 7)
theorem t226696_ok : checkTreeNode 11 72 16 [1,9,15,8,4,7,6,0,2,3] [14] [] t226696 = true := by
  decide +kernel
def t226695 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226695_ok : checkTreeNode 11 72 16 [1,9,0,8,4,7,6,0,2,3] [15,14] [] t226695 = true := by
  decide +kernel
def t226694 : CertTree := (.conflictDup 4 7 7 9)
theorem t226694_ok : checkTreeNode 11 72 16 [1,8,10,12,4,7,6,15,2,3] [14] [] t226694 = true := by
  decide +kernel
def t226693 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226693_ok : checkTreeNode 11 72 16 [1,8,10,12,4,7,6,0,2,3] [15,14] [] t226693 = true := by
  decide +kernel
def t226692 : CertTree := (.conflictDup 2 4 7 10)
theorem t226692_ok : checkTreeNode 11 72 16 [1,9,13,7,4,8,6,15,2,3] [] [] t226692 = true := by
  decide +kernel
def t226691 : CertTree := (.branch false t228956 [(7,t228957)])
theorem t226691_ok : checkTreeNode 11 72 16 [1,9,13,7,4,8,6,0,2,3] [15] [] t226691 = true := by
  dsimp only [t226691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228956_ok,t228957_ok]
  decide +kernel
def t226690 : CertTree := (.dual 11 [(1,p 0x3c518828c2)] [])
theorem t226690_ok : checkTreeNode 11 72 16 [1,9,0,7,4,8,6,15,2,3] [13] [] t226690 = true := by
  decide +kernel
def t226689 : CertTree := (.conflictDup 0 3 3 7)
theorem t226689_ok : checkTreeNode 11 72 16 [1,9,15,7,4,8,6,0,2,3] [13] [] t226689 = true := by
  decide +kernel
def t226688 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t226688_ok : checkTreeNode 11 72 16 [1,9,0,7,4,8,6,0,2,3] [15,13] [] t226688 = true := by
  decide +kernel
def t222280 : CertTree := (.conflictDup 3 6 7 10)
theorem t222280_ok : checkTreeNode 11 72 15 [1,9,0,8,4,7,6,14,2,3] [] [] t222280 = true := by
  decide +kernel
def t222279 : CertTree := (.branch false t226698 [(7,t226699)])
theorem t222279_ok : checkTreeNode 11 72 15 [1,9,14,8,4,7,6,0,2,3] [] [] t222279 = true := by
  dsimp only [t222279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226698_ok,t226699_ok]
  decide +kernel
def t222278 : CertTree := (.branch false t226695 [(2,t226696),(7,t226697)])
theorem t222278_ok : checkTreeNode 11 72 15 [1,9,0,8,4,7,6,0,2,3] [14] [] t222278 = true := by
  dsimp only [t222278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226695_ok,t226696_ok,t226697_ok]
  decide +kernel
def t222277 : CertTree := (.conflictDup 0 3 7 10)
theorem t222277_ok : checkTreeNode 11 72 15 [1,8,10,12,4,7,6,14,2,3] [] [] t222277 = true := by
  decide +kernel
def t222276 : CertTree := (.branch false t226693 [(7,t226694)])
theorem t222276_ok : checkTreeNode 11 72 15 [1,8,10,12,4,7,6,0,2,3] [14] [] t222276 = true := by
  dsimp only [t222276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226693_ok,t226694_ok]
  decide +kernel
def t222275 : CertTree := (.conflictDup 0 3 7 10)
theorem t222275_ok : checkTreeNode 11 72 15 [1,8,10,0,4,7,6,14,2,3] [12] [] t222275 = true := by
  decide +kernel
def t222274 : CertTree := (.conflictDup 1 3 3 5)
theorem t222274_ok : checkTreeNode 11 72 15 [1,8,10,14,4,7,6,0,2,3] [12] [] t222274 = true := by
  decide +kernel
def t222273 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222273_ok : checkTreeNode 11 72 15 [1,8,10,0,4,7,6,0,2,3] [14,12] [] t222273 = true := by
  decide +kernel
def t222272 : CertTree := (.branch false t226691 [(7,t226692)])
theorem t222272_ok : checkTreeNode 11 72 15 [1,9,13,7,4,8,6,0,2,3] [] [] t222272 = true := by
  dsimp only [t222272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226691_ok,t226692_ok]
  decide +kernel
def t222271 : CertTree := (.branch false t226688 [(2,t226689),(7,t226690)])
theorem t222271_ok : checkTreeNode 11 72 15 [1,9,0,7,4,8,6,0,2,3] [13] [] t222271 = true := by
  dsimp only [t222271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226688_ok,t226689_ok,t226690_ok]
  decide +kernel
def t222270 : CertTree := (.conflictDup 2 4 6 10)
theorem t222270_ok : checkTreeNode 11 72 15 [1,8,14,7,4,13,6,10,2,3] [] [] t222270 = true := by
  decide +kernel
def t222269 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t222269_ok : checkTreeNode 11 72 15 [1,8,0,7,4,13,6,10,2,3] [14] [] t222269 = true := by
  decide +kernel
def t222268 : CertTree := (.conflictDup 4 7 7 10)
theorem t222268_ok : checkTreeNode 11 72 15 [1,7,10,12,4,9,6,14,2,3] [11] [] t222268 = true := by
  decide +kernel
def t222267 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222267_ok : checkTreeNode 11 72 15 [1,7,10,12,4,9,6,0,2,3] [14,11] [] t222267 = true := by
  decide +kernel
def t212017 : CertTree := (.conflictDup 0 3 4 6)
theorem t212017_ok : checkTreeNode 11 72 14 [1,9,7,0,4,13,12,6,2,3] [] [] t212017 = true := by
  decide +kernel
def t212016 : CertTree := (.conflictDup 2 4 6 9)
theorem t212016_ok : checkTreeNode 11 72 14 [1,9,7,13,4,0,12,6,2,3] [] [] t212016 = true := by
  decide +kernel
def t212015 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t212015_ok : checkTreeNode 11 72 14 [1,9,7,0,4,0,12,6,2,3] [13] [] t212015 = true := by
  decide +kernel
def t212014 : CertTree := (.branch false t222278 [(2,t222279),(7,t222280)])
theorem t212014_ok : checkTreeNode 11 72 14 [1,9,0,8,4,7,6,0,2,3] [] [] t212014 = true := by
  dsimp only [t212014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222278_ok,t222279_ok,t222280_ok]
  decide +kernel
def t212013 : CertTree := (.branch false t222276 [(7,t222277)])
theorem t212013_ok : checkTreeNode 11 72 14 [1,8,10,12,4,7,6,0,2,3] [] [] t212013 = true := by
  dsimp only [t212013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222276_ok,t222277_ok]
  decide +kernel
def t212012 : CertTree := (.branch false t222273 [(3,t222274),(7,t222275)])
theorem t212012_ok : checkTreeNode 11 72 14 [1,8,10,0,4,7,6,0,2,3] [12] [] t212012 = true := by
  dsimp only [t212012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222273_ok,t222274_ok,t222275_ok]
  decide +kernel
def t212011 : CertTree := (.conflictDup 4 7 7 10)
theorem t212011_ok : checkTreeNode 11 72 14 [1,9,0,7,4,8,6,13,2,3] [] [] t212011 = true := by
  decide +kernel
def t212010 : CertTree := (.advance 5 7 t222272)
theorem t212010_ok : checkTreeNode 11 72 14 [1,9,13,7,4,8,6,0,2,3] [] [] t212010 = true := by
  dsimp only [t212010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222272_ok]
  decide +kernel
def t212009 : CertTree := (.advance 5 7 t222271)
theorem t212009_ok : checkTreeNode 11 72 14 [1,9,0,7,4,8,6,0,2,3] [13] [] t212009 = true := by
  dsimp only [t212009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222271_ok]
  decide +kernel
def t212008 : CertTree := (.branch false t222269 [(2,t222270)])
theorem t212008_ok : checkTreeNode 11 72 14 [1,8,0,7,4,13,6,10,2,3] [] [] t212008 = true := by
  dsimp only [t212008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222269_ok,t222270_ok]
  decide +kernel
def t212007 : CertTree := (.conflictDup 1 3 6 10)
theorem t212007_ok : checkTreeNode 11 72 14 [1,8,13,7,4,0,6,10,2,3] [] [] t212007 = true := by
  decide +kernel
def t212006 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t212006_ok : checkTreeNode 11 72 14 [1,8,0,7,4,0,6,10,2,3] [13] [] t212006 = true := by
  decide +kernel
def t212005 : CertTree := (.conflictDup 3 6 6 9)
theorem t212005_ok : checkTreeNode 11 72 14 [1,8,0,7,4,10,6,13,2,3] [12] [] t212005 = true := by
  decide +kernel
def t212004 : CertTree := (.conflictDup 2 4 4 7)
theorem t212004_ok : checkTreeNode 11 72 14 [1,8,13,7,4,10,6,0,2,3] [12] [] t212004 = true := by
  decide +kernel
def t212003 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212003_ok : checkTreeNode 11 72 14 [1,8,0,7,4,10,6,0,2,3] [13,12] [] t212003 = true := by
  decide +kernel
def t212002 : CertTree := (.conflictDup 5 7 7 10)
theorem t212002_ok : checkTreeNode 11 72 14 [1,8,0,7,4,12,6,13,2,3] [10] [] t212002 = true := by
  decide +kernel
def t212001 : CertTree := (.conflictDup 0 3 4 7)
theorem t212001_ok : checkTreeNode 11 72 14 [1,8,13,7,4,12,6,0,2,3] [10] [] t212001 = true := by
  decide +kernel
def t212000 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212000_ok : checkTreeNode 11 72 14 [1,8,0,7,4,12,6,0,2,3] [13,10] [] t212000 = true := by
  decide +kernel
def t211999 : CertTree := (.conflictDup 4 7 7 10)
theorem t211999_ok : checkTreeNode 11 72 14 [1,9,7,0,4,8,6,13,2,3] [11] [] t211999 = true := by
  decide +kernel
def t211998 : CertTree := (.conflictDup 0 3 3 5)
theorem t211998_ok : checkTreeNode 11 72 14 [1,9,7,13,4,8,6,0,2,3] [11] [] t211998 = true := by
  decide +kernel
def t211997 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t211997_ok : checkTreeNode 11 72 14 [1,9,7,0,4,8,6,0,2,3] [13,11] [] t211997 = true := by
  decide +kernel
def t211996 : CertTree := (.branch false t222267 [(7,t222268)])
theorem t211996_ok : checkTreeNode 11 72 14 [1,7,10,12,4,9,6,0,2,3] [11] [] t211996 = true := by
  dsimp only [t211996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222267_ok,t222268_ok]
  decide +kernel
def t211995 : CertTree := (.conflictDup 4 6 7 9)
theorem t211995_ok : checkTreeNode 11 72 14 [1,7,12,10,4,11,6,13,2,3] [9] [] t211995 = true := by
  decide +kernel
def t211994 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t211994_ok : checkTreeNode 11 72 14 [1,7,12,10,4,11,6,0,2,3] [13,9] [] t211994 = true := by
  decide +kernel
def t191721 : CertTree := (.conflictDup 2 4 5 7)
theorem t191721_ok : checkTreeNode 11 72 13 [1,0,7,12,4,10,9,6,2,3] [] [] t191721 = true := by
  decide +kernel
def t191720 : CertTree := (.conflictDup 0 3 6 10)
theorem t191720_ok : checkTreeNode 11 72 13 [1,12,7,0,4,10,9,6,2,3] [] [] t191720 = true := by
  decide +kernel
def t191719 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t191719_ok : checkTreeNode 11 72 13 [1,0,7,0,4,10,9,6,2,3] [12] [] t191719 = true := by
  decide +kernel
def t191718 : CertTree := (.conflictDup 3 5 6 8)
theorem t191718_ok : checkTreeNode 11 72 13 [1,0,7,12,4,9,10,6,2,3] [] [] t191718 = true := by
  decide +kernel
def t191717 : CertTree := (.conflictDup 1 3 5 7)
theorem t191717_ok : checkTreeNode 11 72 13 [1,12,7,0,4,9,10,6,2,3] [] [] t191717 = true := by
  decide +kernel
def t191716 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t191716_ok : checkTreeNode 11 72 13 [1,0,7,0,4,9,10,6,2,3] [12] [] t191716 = true := by
  decide +kernel
def t191715 : CertTree := (.conflictDup 3 6 6 10)
theorem t191715_ok : checkTreeNode 11 72 13 [1,0,7,10,4,9,12,6,2,3] [] [] t191715 = true := by
  decide +kernel
def t191714 : CertTree := (.conflictDup 0 2 4 6)
theorem t191714_ok : checkTreeNode 11 72 13 [1,12,7,10,4,9,0,6,2,3] [] [] t191714 = true := by
  decide +kernel
def t191713 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t191713_ok : checkTreeNode 11 72 13 [1,0,7,10,4,9,0,6,2,3] [12] [] t191713 = true := by
  decide +kernel
def t191712 : CertTree := (.conflictDup 3 6 6 10)
theorem t191712_ok : checkTreeNode 11 72 13 [1,0,7,9,4,10,12,6,2,3] [] [] t191712 = true := by
  decide +kernel
def t191711 : CertTree := (.conflictDup 0 2 3 5)
theorem t191711_ok : checkTreeNode 11 72 13 [1,12,7,9,4,10,0,6,2,3] [] [] t191711 = true := by
  decide +kernel
def t191710 : CertTree := (.dual 1 [(1,p 0x739c1084)] [])
theorem t191710_ok : checkTreeNode 11 72 13 [1,0,7,9,4,10,0,6,2,3] [12] [] t191710 = true := by
  decide +kernel
def t191709 : CertTree := (.branch false t212015 [(3,t212016),(5,t212017)])
theorem t191709_ok : checkTreeNode 11 72 13 [1,9,7,0,4,0,12,6,2,3] [] [] t191709 = true := by
  dsimp only [t191709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212015_ok,t212016_ok,t212017_ok]
  decide +kernel
def t191708 : CertTree := (.conflictDup 1 3 4 6)
theorem t191708_ok : checkTreeNode 11 72 13 [1,9,7,0,4,12,0,6,2,3] [] [] t191708 = true := by
  decide +kernel
def t191707 : CertTree := (.conflictDup 1 3 3 5)
theorem t191707_ok : checkTreeNode 11 72 13 [1,9,7,12,4,0,0,6,2,3] [] [] t191707 = true := by
  decide +kernel
def t191706 : CertTree := (.dual 10002 [(417,p 0x154c631468c41842082102),(625,p 0x55118c5162906),(833,p 0x4cd18c5162906),(417,p 0x44d18c5122106),(2083,p 0x318c)] [])
theorem t191706_ok : checkTreeNode 11 72 13 [1,9,7,0,4,0,0,6,2,3] [12] [] t191706 = true := by
  decide +kernel
def t191705 : CertTree := (.advance 5 7 t212014)
theorem t191705_ok : checkTreeNode 11 72 13 [1,9,0,8,4,7,6,0,2,3] [] [] t191705 = true := by
  dsimp only [t191705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212014_ok]
  decide +kernel
def t191704 : CertTree := (.conflictDup 4 7 7 10)
theorem t191704_ok : checkTreeNode 11 72 13 [1,8,0,10,4,7,6,12,2,3] [] [] t191704 = true := by
  decide +kernel
def t191703 : CertTree := (.conflictDup 0 3 3 6)
theorem t191703_ok : checkTreeNode 11 72 13 [1,8,12,10,4,7,6,0,2,3] [] [] t191703 = true := by
  decide +kernel
def t191702 : CertTree := (.dual 2 [(1,p 0x942018c6),(1,p 0x18c6)] [])
theorem t191702_ok : checkTreeNode 11 72 13 [1,8,0,10,4,7,6,0,2,3] [12] [] t191702 = true := by
  decide +kernel
def t191701 : CertTree := (.conflictDup 4 7 7 10)
theorem t191701_ok : checkTreeNode 11 72 13 [1,8,10,0,4,7,6,12,2,3] [] [] t191701 = true := by
  decide +kernel
def t191700 : CertTree := (.advance 5 7 t212013)
theorem t191700_ok : checkTreeNode 11 72 13 [1,8,10,12,4,7,6,0,2,3] [] [] t191700 = true := by
  dsimp only [t191700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212013_ok]
  decide +kernel
def t191699 : CertTree := (.advance 5 7 t212012)
theorem t191699_ok : checkTreeNode 11 72 13 [1,8,10,0,4,7,6,0,2,3] [12] [] t191699 = true := by
  dsimp only [t191699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212012_ok]
  decide +kernel
def t191698 : CertTree := (.branch false t212009 [(2,t212010),(7,t212011)])
theorem t191698_ok : checkTreeNode 11 72 13 [1,9,0,7,4,8,6,0,2,3] [] [] t191698 = true := by
  dsimp only [t191698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212009_ok,t212010_ok,t212011_ok]
  decide +kernel
def t191697 : CertTree := (.conflictDup 1 3 7 10)
theorem t191697_ok : checkTreeNode 11 72 13 [1,9,8,7,4,0,6,12,2,3] [] [] t191697 = true := by
  decide +kernel
def t191696 : CertTree := (.conflictDup 0 3 5 7)
theorem t191696_ok : checkTreeNode 11 72 13 [1,9,8,7,4,12,6,0,2,3] [] [] t191696 = true := by
  decide +kernel
def t191695 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t191695_ok : checkTreeNode 11 72 13 [1,9,8,7,4,0,6,0,2,3] [12] [] t191695 = true := by
  decide +kernel
def t191694 : CertTree := (.branch false t212006 [(2,t212007),(5,t212008)])
theorem t191694_ok : checkTreeNode 11 72 13 [1,8,0,7,4,0,6,10,2,3] [] [] t191694 = true := by
  dsimp only [t191694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212006_ok,t212007_ok,t212008_ok]
  decide +kernel
def t191693 : CertTree := (.conflictDup 4 6 7 9)
theorem t191693_ok : checkTreeNode 11 72 13 [1,8,0,7,4,10,6,12,2,3] [] [] t191693 = true := by
  decide +kernel
def t191692 : CertTree := (.conflictDup 1 3 4 7)
theorem t191692_ok : checkTreeNode 11 72 13 [1,8,12,7,4,10,6,0,2,3] [] [] t191692 = true := by
  decide +kernel
def t191691 : CertTree := (.branch false t212003 [(2,t212004),(7,t212005)])
theorem t191691_ok : checkTreeNode 11 72 13 [1,8,0,7,4,10,6,0,2,3] [12] [] t191691 = true := by
  dsimp only [t191691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212003_ok,t212004_ok,t212005_ok]
  decide +kernel
def t191690 : CertTree := (.conflictDup 2 4 7 10)
theorem t191690_ok : checkTreeNode 11 72 13 [1,8,10,7,4,0,6,12,2,3] [] [] t191690 = true := by
  decide +kernel
def t191689 : CertTree := (.conflictDup 1 3 5 7)
theorem t191689_ok : checkTreeNode 11 72 13 [1,8,10,7,4,12,6,0,2,3] [] [] t191689 = true := by
  decide +kernel
def t191688 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t191688_ok : checkTreeNode 11 72 13 [1,8,10,7,4,0,6,0,2,3] [12] [] t191688 = true := by
  decide +kernel
def t191687 : CertTree := (.dual 5 [(1,p 0x3c731431882c318818c2)] [])
theorem t191687_ok : checkTreeNode 11 72 13 [1,8,0,7,4,0,6,12,2,3] [10] [] t191687 = true := by
  decide +kernel
def t191686 : CertTree := (.branch false t212000 [(2,t212001),(7,t212002)])
theorem t191686_ok : checkTreeNode 11 72 13 [1,8,0,7,4,12,6,0,2,3] [10] [] t191686 = true := by
  dsimp only [t191686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212000_ok,t212001_ok,t212002_ok]
  decide +kernel
def t191685 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t191685_ok : checkTreeNode 11 72 13 [1,8,12,7,4,0,6,0,2,3] [10] [] t191685 = true := by
  decide +kernel
def t191684 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t191684_ok : checkTreeNode 11 72 13 [1,8,0,7,4,0,6,0,2,3] [12,10] [] t191684 = true := by
  decide +kernel
def t191683 : CertTree := (.branch false t211997 [(3,t211998),(7,t211999)])
theorem t191683_ok : checkTreeNode 11 72 13 [1,9,7,0,4,8,6,0,2,3] [11] [] t191683 = true := by
  dsimp only [t191683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211997_ok,t211998_ok,t211999_ok]
  decide +kernel
def t191682 : CertTree := (.conflictDup 3 5 7 9)
theorem t191682_ok : checkTreeNode 11 72 13 [1,7,0,10,4,9,6,12,2,3] [11] [] t191682 = true := by
  decide +kernel
def t191681 : CertTree := (.conflictDup 1 3 4 7)
theorem t191681_ok : checkTreeNode 11 72 13 [1,7,12,10,4,9,6,0,2,3] [11] [] t191681 = true := by
  decide +kernel
def t191680 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191680_ok : checkTreeNode 11 72 13 [1,7,0,10,4,9,6,0,2,3] [12,11] [] t191680 = true := by
  decide +kernel
def t191679 : CertTree := (.conflictDup 1 3 7 10)
theorem t191679_ok : checkTreeNode 11 72 13 [1,7,10,0,4,9,6,12,2,3] [11] [] t191679 = true := by
  decide +kernel
def t191678 : CertTree := (.advance 4 6 t211996)
theorem t191678_ok : checkTreeNode 11 72 13 [1,7,10,12,4,9,6,0,2,3] [11] [] t191678 = true := by
  dsimp only [t191678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211996_ok]
  decide +kernel
def t191677 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191677_ok : checkTreeNode 11 72 13 [1,7,10,0,4,9,6,0,2,3] [12,11] [] t191677 = true := by
  decide +kernel
def t191676 : CertTree := (.conflictDup 4 6 7 9)
theorem t191676_ok : checkTreeNode 11 72 13 [1,7,0,9,4,10,6,12,2,3] [11] [] t191676 = true := by
  decide +kernel
def t191675 : CertTree := (.conflictDup 0 3 4 7)
theorem t191675_ok : checkTreeNode 11 72 13 [1,7,12,9,4,10,6,0,2,3] [11] [] t191675 = true := by
  decide +kernel
def t191674 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191674_ok : checkTreeNode 11 72 13 [1,7,0,9,4,10,6,0,2,3] [12,11] [] t191674 = true := by
  decide +kernel
def t191673 : CertTree := (.conflictDup 1 3 7 10)
theorem t191673_ok : checkTreeNode 11 72 13 [1,7,10,9,4,0,6,12,2,3] [11] [] t191673 = true := by
  decide +kernel
def t191672 : CertTree := (.conflictDup 0 3 5 7)
theorem t191672_ok : checkTreeNode 11 72 13 [1,7,10,9,4,12,6,0,2,3] [11] [] t191672 = true := by
  decide +kernel
def t191671 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191671_ok : checkTreeNode 11 72 13 [1,7,10,9,4,0,6,0,2,3] [12,11] [] t191671 = true := by
  decide +kernel
def t191670 : CertTree := (.conflictDup 5 7 7 10)
theorem t191670_ok : checkTreeNode 11 72 13 [1,7,0,9,4,11,6,12,2,3] [10] [] t191670 = true := by
  decide +kernel
def t191669 : CertTree := (.conflictDup 2 4 4 7)
theorem t191669_ok : checkTreeNode 11 72 13 [1,7,12,9,4,11,6,0,2,3] [10] [] t191669 = true := by
  decide +kernel
def t191668 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191668_ok : checkTreeNode 11 72 13 [1,7,0,9,4,11,6,0,2,3] [12,10] [] t191668 = true := by
  decide +kernel
def t191667 : CertTree := (.conflictDup 2 4 6 9)
theorem t191667_ok : checkTreeNode 11 72 13 [1,7,11,9,4,0,6,12,2,3] [10] [] t191667 = true := by
  decide +kernel
def t191666 : CertTree := (.conflictDup 1 3 5 7)
theorem t191666_ok : checkTreeNode 11 72 13 [1,7,11,9,4,12,6,0,2,3] [10] [] t191666 = true := by
  decide +kernel
def t191665 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191665_ok : checkTreeNode 11 72 13 [1,7,11,9,4,0,6,0,2,3] [12,10] [] t191665 = true := by
  decide +kernel
def t191664 : CertTree := (.conflictDup 0 3 7 10)
theorem t191664_ok : checkTreeNode 11 72 13 [1,7,9,10,4,0,6,12,2,3] [11] [] t191664 = true := by
  decide +kernel
def t191663 : CertTree := (.conflictDup 1 3 4 6)
theorem t191663_ok : checkTreeNode 11 72 13 [1,7,9,10,4,12,6,0,2,3] [11] [] t191663 = true := by
  decide +kernel
def t191662 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191662_ok : checkTreeNode 11 72 13 [1,7,9,10,4,0,6,0,2,3] [12,11] [] t191662 = true := by
  decide +kernel
def t191661 : CertTree := (.conflictDup 0 3 7 10)
theorem t191661_ok : checkTreeNode 11 72 13 [1,7,9,11,4,0,6,12,2,3] [10] [] t191661 = true := by
  decide +kernel
def t191660 : CertTree := (.conflictDup 1 3 4 6)
theorem t191660_ok : checkTreeNode 11 72 13 [1,7,9,11,4,12,6,0,2,3] [10] [] t191660 = true := by
  decide +kernel
def t191659 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191659_ok : checkTreeNode 11 72 13 [1,7,9,11,4,0,6,0,2,3] [12,10] [] t191659 = true := by
  decide +kernel
def t191658 : CertTree := (.conflictDup 4 6 7 9)
theorem t191658_ok : checkTreeNode 11 72 13 [1,7,0,11,4,10,6,12,2,3] [9] [] t191658 = true := by
  decide +kernel
def t191657 : CertTree := (.conflictDup 0 3 4 7)
theorem t191657_ok : checkTreeNode 11 72 13 [1,7,12,11,4,10,6,0,2,3] [9] [] t191657 = true := by
  decide +kernel
def t191656 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191656_ok : checkTreeNode 11 72 13 [1,7,0,11,4,10,6,0,2,3] [12,9] [] t191656 = true := by
  decide +kernel
def t191655 : CertTree := (.conflictDup 4 6 7 9)
theorem t191655_ok : checkTreeNode 11 72 13 [1,7,11,0,4,10,6,12,2,3] [9] [] t191655 = true := by
  decide +kernel
def t191654 : CertTree := (.conflictDup 3 5 5 7)
theorem t191654_ok : checkTreeNode 11 72 13 [1,7,11,12,4,10,6,0,2,3] [9] [] t191654 = true := by
  decide +kernel
def t191653 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191653_ok : checkTreeNode 11 72 13 [1,7,11,0,4,10,6,0,2,3] [12,9] [] t191653 = true := by
  decide +kernel
def t191652 : CertTree := (.conflictDup 5 7 7 10)
theorem t191652_ok : checkTreeNode 11 72 13 [1,7,0,10,4,11,6,12,2,3] [9] [] t191652 = true := by
  decide +kernel
def t191651 : CertTree := (.branch false t211994 [(7,t211995)])
theorem t191651_ok : checkTreeNode 11 72 13 [1,7,12,10,4,11,6,0,2,3] [9] [] t191651 = true := by
  dsimp only [t191651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211994_ok,t211995_ok]
  decide +kernel
def t191650 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191650_ok : checkTreeNode 11 72 13 [1,7,0,10,4,11,6,0,2,3] [12,9] [] t191650 = true := by
  decide +kernel
def t191649 : CertTree := (.conflictDup 3 5 7 9)
theorem t191649_ok : checkTreeNode 11 72 13 [1,7,11,10,4,0,6,12,2,3] [9] [] t191649 = true := by
  decide +kernel
def t191648 : CertTree := (.conflictDup 1 3 5 7)
theorem t191648_ok : checkTreeNode 11 72 13 [1,7,11,10,4,12,6,0,2,3] [9] [] t191648 = true := by
  decide +kernel
def t191647 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191647_ok : checkTreeNode 11 72 13 [1,7,11,10,4,0,6,0,2,3] [12,9] [] t191647 = true := by
  decide +kernel
def t191646 : CertTree := (.conflictDup 1 3 7 10)
theorem t191646_ok : checkTreeNode 11 72 13 [1,7,10,11,4,0,6,12,2,3] [9] [] t191646 = true := by
  decide +kernel
def t191645 : CertTree := (.conflictDup 0 3 5 7)
theorem t191645_ok : checkTreeNode 11 72 13 [1,7,10,11,4,12,6,0,2,3] [9] [] t191645 = true := by
  decide +kernel
def t191644 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191644_ok : checkTreeNode 11 72 13 [1,7,10,11,4,0,6,0,2,3] [12,9] [] t191644 = true := by
  decide +kernel
def t162303 : CertTree := (.branch false t191719 [(1,t191720),(3,t191721)])
theorem t162303_ok : checkTreeNode 11 72 12 [1,0,7,0,4,10,9,6,2,3] [] [] t162303 = true := by
  dsimp only [t162303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191719_ok,t191720_ok,t191721_ok]
  decide +kernel
def t162302 : CertTree := (.branch false t191716 [(1,t191717),(3,t191718)])
theorem t162302_ok : checkTreeNode 11 72 12 [1,0,7,0,4,9,10,6,2,3] [] [] t162302 = true := by
  dsimp only [t162302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191716_ok,t191717_ok,t191718_ok]
  decide +kernel
def t162301 : CertTree := (.branch false t191713 [(1,t191714),(6,t191715)])
theorem t162301_ok : checkTreeNode 11 72 12 [1,0,7,10,4,9,0,6,2,3] [] [] t162301 = true := by
  dsimp only [t162301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191713_ok,t191714_ok,t191715_ok]
  decide +kernel
def t162300 : CertTree := (.branch false t191710 [(1,t191711),(6,t191712)])
theorem t162300_ok : checkTreeNode 11 72 12 [1,0,7,9,4,10,0,6,2,3] [] [] t162300 = true := by
  dsimp only [t162300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191710_ok,t191711_ok,t191712_ok]
  decide +kernel
def t162299 : CertTree := (.branch false t191706 [(3,t191707),(5,t191708),(6,t191709)])
theorem t162299_ok : checkTreeNode 11 72 12 [1,9,7,0,4,0,0,6,2,3] [] [] t162299 = true := by
  dsimp only [t162299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191706_ok,t191707_ok,t191708_ok,t191709_ok]
  decide +kernel
def t162298 : CertTree := (.advance 3 5 t191705)
theorem t162298_ok : checkTreeNode 11 72 12 [1,9,0,8,4,7,6,0,2,3] [] [] t162298 = true := by
  dsimp only [t162298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191705_ok]
  decide +kernel
def t162297 : CertTree := (.branch false t191702 [(2,t191703),(7,t191704)])
theorem t162297_ok : checkTreeNode 11 72 12 [1,8,0,10,4,7,6,0,2,3] [] [] t162297 = true := by
  dsimp only [t162297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191702_ok,t191703_ok,t191704_ok]
  decide +kernel
def t162296 : CertTree := (.branch false t191699 [(3,t191700),(7,t191701)])
theorem t162296_ok : checkTreeNode 11 72 12 [1,8,10,0,4,7,6,0,2,3] [] [] t162296 = true := by
  dsimp only [t162296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191699_ok,t191700_ok,t191701_ok]
  decide +kernel
def t162295 : CertTree := (.advance 4 6 t191698)
theorem t162295_ok : checkTreeNode 11 72 12 [1,9,0,7,4,8,6,0,2,3] [] [] t162295 = true := by
  dsimp only [t162295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191698_ok]
  decide +kernel
def t162294 : CertTree := (.branch false t191695 [(5,t191696),(7,t191697)])
theorem t162294_ok : checkTreeNode 11 72 12 [1,9,8,7,4,0,6,0,2,3] [] [] t162294 = true := by
  dsimp only [t162294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191695_ok,t191696_ok,t191697_ok]
  decide +kernel
def t162293 : CertTree := (.advance 7 9 t191694)
theorem t162293_ok : checkTreeNode 11 72 12 [1,8,0,7,4,0,6,10,2,3] [] [] t162293 = true := by
  dsimp only [t162293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191694_ok]
  decide +kernel
def t162292 : CertTree := (.branch false t191691 [(2,t191692),(7,t191693)])
theorem t162292_ok : checkTreeNode 11 72 12 [1,8,0,7,4,10,6,0,2,3] [] [] t162292 = true := by
  dsimp only [t162292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191691_ok,t191692_ok,t191693_ok]
  decide +kernel
def t162291 : CertTree := (.branch false t191688 [(5,t191689),(7,t191690)])
theorem t162291_ok : checkTreeNode 11 72 12 [1,8,10,7,4,0,6,0,2,3] [] [] t162291 = true := by
  dsimp only [t162291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191688_ok,t191689_ok,t191690_ok]
  decide +kernel
def t162290 : CertTree := (.branch false t191684 [(2,t191685),(5,t191686),(7,t191687)])
theorem t162290_ok : checkTreeNode 11 72 12 [1,8,0,7,4,0,6,0,2,3] [10] [] t162290 = true := by
  dsimp only [t162290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191684_ok,t191685_ok,t191686_ok,t191687_ok]
  decide +kernel
def t162289 : CertTree := (.conflictDup 1 3 7 10)
theorem t162289_ok : checkTreeNode 11 72 12 [1,9,7,0,4,8,6,11,2,3] [] [] t162289 = true := by
  decide +kernel
def t162288 : CertTree := (.conflictDup 2 4 4 7)
theorem t162288_ok : checkTreeNode 11 72 12 [1,9,7,11,4,8,6,0,2,3] [] [] t162288 = true := by
  decide +kernel
def t162287 : CertTree := (.advance 4 6 t191683)
theorem t162287_ok : checkTreeNode 11 72 12 [1,9,7,0,4,8,6,0,2,3] [11] [] t162287 = true := by
  dsimp only [t162287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191683_ok]
  decide +kernel
def t162286 : CertTree := (.conflictDup 1 3 7 10)
theorem t162286_ok : checkTreeNode 11 72 12 [1,9,7,8,4,0,6,11,2,3] [] [] t162286 = true := by
  decide +kernel
def t162285 : CertTree := (.conflictDup 0 3 5 7)
theorem t162285_ok : checkTreeNode 11 72 12 [1,9,7,8,4,11,6,0,2,3] [] [] t162285 = true := by
  decide +kernel
def t162284 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162284_ok : checkTreeNode 11 72 12 [1,9,7,8,4,0,6,0,2,3] [11] [] t162284 = true := by
  decide +kernel
def t162283 : CertTree := (.conflictDup 0 3 7 10)
theorem t162283_ok : checkTreeNode 11 72 12 [1,8,7,10,4,0,6,11,2,3] [] [] t162283 = true := by
  decide +kernel
def t162282 : CertTree := (.conflictDup 2 4 5 7)
theorem t162282_ok : checkTreeNode 11 72 12 [1,8,7,10,4,11,6,0,2,3] [] [] t162282 = true := by
  decide +kernel
def t162281 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162281_ok : checkTreeNode 11 72 12 [1,8,7,10,4,0,6,0,2,3] [11] [] t162281 = true := by
  decide +kernel
def t162280 : CertTree := (.conflictDup 0 3 7 10)
theorem t162280_ok : checkTreeNode 11 72 12 [1,8,7,0,4,0,6,11,2,3] [10] [] t162280 = true := by
  decide +kernel
def t162279 : CertTree := (.conflictDup 1 3 4 6)
theorem t162279_ok : checkTreeNode 11 72 12 [1,8,7,0,4,11,6,0,2,3] [10] [] t162279 = true := by
  decide +kernel
def t162278 : CertTree := (.conflictDup 1 3 3 5)
theorem t162278_ok : checkTreeNode 11 72 12 [1,8,7,11,4,0,6,0,2,3] [10] [] t162278 = true := by
  decide +kernel
def t162277 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162277_ok : checkTreeNode 11 72 12 [1,8,7,0,4,0,6,0,2,3] [11,10] [] t162277 = true := by
  decide +kernel
def t162276 : CertTree := (.conflictDup 4 6 7 9)
theorem t162276_ok : checkTreeNode 11 72 12 [1,7,0,10,4,9,6,11,2,3] [] [] t162276 = true := by
  decide +kernel
def t162275 : CertTree := (.conflictDup 0 3 4 7)
theorem t162275_ok : checkTreeNode 11 72 12 [1,7,11,10,4,9,6,0,2,3] [] [] t162275 = true := by
  decide +kernel
def t162274 : CertTree := (.branch false t191680 [(2,t191681),(7,t191682)])
theorem t162274_ok : checkTreeNode 11 72 12 [1,7,0,10,4,9,6,0,2,3] [11] [] t162274 = true := by
  dsimp only [t162274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191680_ok,t191681_ok,t191682_ok]
  decide +kernel
def t162273 : CertTree := (.conflictDup 4 6 7 9)
theorem t162273_ok : checkTreeNode 11 72 12 [1,7,10,0,4,9,6,11,2,3] [] [] t162273 = true := by
  decide +kernel
def t162272 : CertTree := (.conflictDup 3 5 5 7)
theorem t162272_ok : checkTreeNode 11 72 12 [1,7,10,11,4,9,6,0,2,3] [] [] t162272 = true := by
  decide +kernel
def t162271 : CertTree := (.branch false t191677 [(3,t191678),(7,t191679)])
theorem t162271_ok : checkTreeNode 11 72 12 [1,7,10,0,4,9,6,0,2,3] [11] [] t162271 = true := by
  dsimp only [t162271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191677_ok,t191678_ok,t191679_ok]
  decide +kernel
def t162270 : CertTree := (.conflictDup 4 6 7 9)
theorem t162270_ok : checkTreeNode 11 72 12 [1,7,0,0,4,9,6,11,2,3] [10] [] t162270 = true := by
  decide +kernel
def t162269 : CertTree := (.conflictDup 3 5 5 7)
theorem t162269_ok : checkTreeNode 11 72 12 [1,7,0,11,4,9,6,0,2,3] [10] [] t162269 = true := by
  decide +kernel
def t162268 : CertTree := (.conflictDup 0 3 4 7)
theorem t162268_ok : checkTreeNode 11 72 12 [1,7,11,0,4,9,6,0,2,3] [10] [] t162268 = true := by
  decide +kernel
def t162267 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t162267_ok : checkTreeNode 11 72 12 [1,7,0,0,4,9,6,0,2,3] [11,10] [] t162267 = true := by
  decide +kernel
def t162266 : CertTree := (.conflictDup 4 6 7 10)
theorem t162266_ok : checkTreeNode 11 72 12 [1,7,0,9,4,11,6,10,2,3] [] [] t162266 = true := by
  decide +kernel
def t162265 : CertTree := (.conflictDup 1 3 6 9)
theorem t162265_ok : checkTreeNode 11 72 12 [1,7,11,9,4,0,6,10,2,3] [] [] t162265 = true := by
  decide +kernel
def t162264 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162264_ok : checkTreeNode 11 72 12 [1,7,0,9,4,0,6,10,2,3] [11] [] t162264 = true := by
  decide +kernel
def t162263 : CertTree := (.conflictDup 5 7 7 10)
theorem t162263_ok : checkTreeNode 11 72 12 [1,7,0,9,4,10,6,11,2,3] [] [] t162263 = true := by
  decide +kernel
def t162262 : CertTree := (.conflictDup 2 4 4 7)
theorem t162262_ok : checkTreeNode 11 72 12 [1,7,11,9,4,10,6,0,2,3] [] [] t162262 = true := by
  decide +kernel
def t162261 : CertTree := (.branch false t191674 [(2,t191675),(7,t191676)])
theorem t162261_ok : checkTreeNode 11 72 12 [1,7,0,9,4,10,6,0,2,3] [11] [] t162261 = true := by
  dsimp only [t162261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191674_ok,t191675_ok,t191676_ok]
  decide +kernel
def t162260 : CertTree := (.conflictDup 3 5 7 9)
theorem t162260_ok : checkTreeNode 11 72 12 [1,7,10,9,4,0,6,11,2,3] [] [] t162260 = true := by
  decide +kernel
def t162259 : CertTree := (.conflictDup 1 3 5 7)
theorem t162259_ok : checkTreeNode 11 72 12 [1,7,10,9,4,11,6,0,2,3] [] [] t162259 = true := by
  decide +kernel
def t162258 : CertTree := (.branch false t191671 [(5,t191672),(7,t191673)])
theorem t162258_ok : checkTreeNode 11 72 12 [1,7,10,9,4,0,6,0,2,3] [11] [] t162258 = true := by
  dsimp only [t162258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191671_ok,t191672_ok,t191673_ok]
  decide +kernel
def t162257 : CertTree := (.conflictDup 3 5 7 9)
theorem t162257_ok : checkTreeNode 11 72 12 [1,7,0,9,4,0,6,11,2,3] [10] [] t162257 = true := by
  decide +kernel
def t162256 : CertTree := (.branch false t191668 [(2,t191669),(7,t191670)])
theorem t162256_ok : checkTreeNode 11 72 12 [1,7,0,9,4,11,6,0,2,3] [10] [] t162256 = true := by
  dsimp only [t162256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191668_ok,t191669_ok,t191670_ok]
  decide +kernel
def t162255 : CertTree := (.branch false t191665 [(5,t191666),(7,t191667)])
theorem t162255_ok : checkTreeNode 11 72 12 [1,7,11,9,4,0,6,0,2,3] [10] [] t162255 = true := by
  dsimp only [t162255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191665_ok,t191666_ok,t191667_ok]
  decide +kernel
def t162254 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162254_ok : checkTreeNode 11 72 12 [1,7,0,9,4,0,6,0,2,3] [11,10] [] t162254 = true := by
  decide +kernel
def t162253 : CertTree := (.conflictDup 1 3 7 10)
theorem t162253_ok : checkTreeNode 11 72 12 [1,7,9,10,4,0,6,11,2,3] [] [] t162253 = true := by
  decide +kernel
def t162252 : CertTree := (.conflictDup 0 3 5 7)
theorem t162252_ok : checkTreeNode 11 72 12 [1,7,9,10,4,11,6,0,2,3] [] [] t162252 = true := by
  decide +kernel
def t162251 : CertTree := (.branch false t191662 [(5,t191663),(7,t191664)])
theorem t162251_ok : checkTreeNode 11 72 12 [1,7,9,10,4,0,6,0,2,3] [11] [] t162251 = true := by
  dsimp only [t162251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191662_ok,t191663_ok,t191664_ok]
  decide +kernel
def t162250 : CertTree := (.conflictDup 1 3 7 10)
theorem t162250_ok : checkTreeNode 11 72 12 [1,7,9,0,4,0,6,11,2,3] [10] [] t162250 = true := by
  decide +kernel
def t162249 : CertTree := (.conflictDup 0 3 5 7)
theorem t162249_ok : checkTreeNode 11 72 12 [1,7,9,0,4,11,6,0,2,3] [10] [] t162249 = true := by
  decide +kernel
def t162248 : CertTree := (.branch false t191659 [(5,t191660),(7,t191661)])
theorem t162248_ok : checkTreeNode 11 72 12 [1,7,9,11,4,0,6,0,2,3] [10] [] t162248 = true := by
  dsimp only [t162248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191659_ok,t191660_ok,t191661_ok]
  decide +kernel
def t162247 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162247_ok : checkTreeNode 11 72 12 [1,7,9,0,4,0,6,0,2,3] [11,10] [] t162247 = true := by
  decide +kernel
def t162246 : CertTree := (.conflictDup 5 7 7 10)
theorem t162246_ok : checkTreeNode 11 72 12 [1,7,0,0,4,10,6,11,2,3] [9] [] t162246 = true := by
  decide +kernel
def t162245 : CertTree := (.branch false t191656 [(2,t191657),(7,t191658)])
theorem t162245_ok : checkTreeNode 11 72 12 [1,7,0,11,4,10,6,0,2,3] [9] [] t162245 = true := by
  dsimp only [t162245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191656_ok,t191657_ok,t191658_ok]
  decide +kernel
def t162244 : CertTree := (.branch false t191653 [(3,t191654),(7,t191655)])
theorem t162244_ok : checkTreeNode 11 72 12 [1,7,11,0,4,10,6,0,2,3] [9] [] t162244 = true := by
  dsimp only [t162244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191653_ok,t191654_ok,t191655_ok]
  decide +kernel
def t162243 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t162243_ok : checkTreeNode 11 72 12 [1,7,0,0,4,10,6,0,2,3] [11,9] [] t162243 = true := by
  decide +kernel
def t162242 : CertTree := (.dual 9 [(1,p 0x3c731431882c318818c2),(1,p 0xf1cc51618c4)] [])
theorem t162242_ok : checkTreeNode 11 72 12 [1,7,0,10,4,0,6,11,2,3] [9] [] t162242 = true := by
  decide +kernel
def t162241 : CertTree := (.branch false t191650 [(2,t191651),(7,t191652)])
theorem t162241_ok : checkTreeNode 11 72 12 [1,7,0,10,4,11,6,0,2,3] [9] [] t162241 = true := by
  dsimp only [t162241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191650_ok,t191651_ok,t191652_ok]
  decide +kernel
def t162240 : CertTree := (.branch false t191647 [(5,t191648),(7,t191649)])
theorem t162240_ok : checkTreeNode 11 72 12 [1,7,11,10,4,0,6,0,2,3] [9] [] t162240 = true := by
  dsimp only [t162240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191647_ok,t191648_ok,t191649_ok]
  decide +kernel
def t162239 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162239_ok : checkTreeNode 11 72 12 [1,7,0,10,4,0,6,0,2,3] [11,9] [] t162239 = true := by
  decide +kernel
def t162238 : CertTree := (.conflictDup 1 3 6 8)
theorem t162238_ok : checkTreeNode 11 72 12 [1,7,10,0,4,0,6,11,2,3] [9] [] t162238 = true := by
  decide +kernel
def t162237 : CertTree := (.conflictDup 1 3 5 7)
theorem t162237_ok : checkTreeNode 11 72 12 [1,7,10,0,4,11,6,0,2,3] [9] [] t162237 = true := by
  decide +kernel
def t162236 : CertTree := (.branch false t191644 [(5,t191645),(7,t191646)])
theorem t162236_ok : checkTreeNode 11 72 12 [1,7,10,11,4,0,6,0,2,3] [9] [] t162236 = true := by
  dsimp only [t162236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191644_ok,t191645_ok,t191646_ok]
  decide +kernel
def t162235 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t162235_ok : checkTreeNode 11 72 12 [1,7,10,0,4,0,6,0,2,3] [11,9] [] t162235 = true := by
  decide +kernel
def t125912 : CertTree := (.advance 7 10 t162303)
theorem t125912_ok : checkTreeNode 11 72 11 [1,0,7,0,4,10,9,6,2,3] [] [] t125912 = true := by
  dsimp only [t125912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162303_ok]
  decide +kernel
def t125911 : CertTree := (.conflictDup 2 4 6 9)
theorem t125911_ok : checkTreeNode 11 72 11 [1,0,7,10,4,0,9,6,2,3] [] [] t125911 = true := by
  decide +kernel
def t125910 : CertTree := (.conflictDup 0 2 7 10)
theorem t125910_ok : checkTreeNode 11 72 11 [1,10,7,0,4,0,9,6,2,3] [] [] t125910 = true := by
  decide +kernel
def t125909 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t125909_ok : checkTreeNode 11 72 11 [1,0,7,0,4,0,9,6,2,3] [10] [] t125909 = true := by
  decide +kernel
def t125908 : CertTree := (.advance 7 10 t162302)
theorem t125908_ok : checkTreeNode 11 72 11 [1,0,7,0,4,9,10,6,2,3] [] [] t125908 = true := by
  dsimp only [t125908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162302_ok]
  decide +kernel
def t125907 : CertTree := (.advance 7 10 t162301)
theorem t125907_ok : checkTreeNode 11 72 11 [1,0,7,10,4,9,0,6,2,3] [] [] t125907 = true := by
  dsimp only [t125907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162301_ok]
  decide +kernel
def t125906 : CertTree := (.conflictDup 0 2 7 10)
theorem t125906_ok : checkTreeNode 11 72 11 [1,10,7,0,4,9,0,6,2,3] [] [] t125906 = true := by
  decide +kernel
def t125905 : CertTree := (.dual 10001 [(1667,p 0x131ce60e728d14830e1882),(833,p 0x1e39cc14840e1882)] [])
theorem t125905_ok : checkTreeNode 11 72 11 [1,0,7,0,4,9,0,6,2,3] [10] [] t125905 = true := by
  decide +kernel
def t125904 : CertTree := (.conflictDup 2 4 6 8)
theorem t125904_ok : checkTreeNode 11 72 11 [1,0,7,9,4,0,10,6,2,3] [] [] t125904 = true := by
  decide +kernel
def t125903 : CertTree := (.advance 7 10 t162300)
theorem t125903_ok : checkTreeNode 11 72 11 [1,0,7,9,4,10,0,6,2,3] [] [] t125903 = true := by
  dsimp only [t125903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162300_ok]
  decide +kernel
def t125902 : CertTree := (.conflictDup 0 2 7 10)
theorem t125902_ok : checkTreeNode 11 72 11 [1,10,7,9,4,0,0,6,2,3] [] [] t125902 = true := by
  decide +kernel
def t125901 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t125901_ok : checkTreeNode 11 72 11 [1,0,7,9,4,0,0,6,2,3] [10] [] t125901 = true := by
  decide +kernel
def t125900 : CertTree := (.advance 7 10 t162299)
theorem t125900_ok : checkTreeNode 11 72 11 [1,9,7,0,4,0,0,6,2,3] [] [] t125900 = true := by
  dsimp only [t125900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162299_ok]
  decide +kernel
def t125899 : CertTree := (.dual 2 [(1,p 0x14840a1082)] [])
theorem t125899_ok : checkTreeNode 11 72 11 [1,0,8,0,4,10,6,7,2,3] [] [] t125899 = true := by
  decide +kernel
def t125898 : CertTree := (.conflictDup 2 4 6 10)
theorem t125898_ok : checkTreeNode 11 72 11 [1,0,8,10,4,0,6,7,2,3] [] [] t125898 = true := by
  decide +kernel
def t125897 : CertTree := (.conflictDup 1 3 6 10)
theorem t125897_ok : checkTreeNode 11 72 11 [1,10,8,0,4,0,6,7,2,3] [] [] t125897 = true := by
  decide +kernel
def t125896 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t125896_ok : checkTreeNode 11 72 11 [1,0,8,0,4,0,6,7,2,3] [10] [] t125896 = true := by
  decide +kernel
def t125895 : CertTree := (.advance 4 6 t162298)
theorem t125895_ok : checkTreeNode 11 72 11 [1,9,0,8,4,7,6,0,2,3] [] [] t125895 = true := by
  dsimp only [t125895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162298_ok]
  decide +kernel
def t125894 : CertTree := (.dual 5 [(1,p 0xd24318818c2),(1,p 0x1218c6)] [])
theorem t125894_ok : checkTreeNode 11 72 11 [1,8,0,0,4,7,6,10,2,3] [] [] t125894 = true := by
  decide +kernel
def t125893 : CertTree := (.advance 4 6 t162297)
theorem t125893_ok : checkTreeNode 11 72 11 [1,8,0,10,4,7,6,0,2,3] [] [] t125893 = true := by
  dsimp only [t125893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162297_ok]
  decide +kernel
def t125892 : CertTree := (.advance 4 6 t162296)
theorem t125892_ok : checkTreeNode 11 72 11 [1,8,10,0,4,7,6,0,2,3] [] [] t125892 = true := by
  dsimp only [t125892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162296_ok]
  decide +kernel
def t125891 : CertTree := (.dual 5 [(1,p 0xa92838d24318818c2),(1,p 0x1218c6)] [])
theorem t125891_ok : checkTreeNode 11 72 11 [1,8,0,0,4,7,6,0,2,3] [10] [] t125891 = true := by
  decide +kernel
def t125890 : CertTree := (.conflictDup 4 6 7 9)
theorem t125890_ok : checkTreeNode 11 72 11 [1,0,9,7,4,8,6,10,2,3] [] [] t125890 = true := by
  decide +kernel
def t125889 : CertTree := (.conflictDup 1 3 3 6)
theorem t125889_ok : checkTreeNode 11 72 11 [1,10,9,7,4,8,6,0,2,3] [] [] t125889 = true := by
  decide +kernel
def t125888 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125888_ok : checkTreeNode 11 72 11 [1,0,9,7,4,8,6,0,2,3] [10] [] t125888 = true := by
  decide +kernel
def t125887 : CertTree := (.advance 3 5 t162295)
theorem t125887_ok : checkTreeNode 11 72 11 [1,9,0,7,4,8,6,0,2,3] [] [] t125887 = true := by
  dsimp only [t125887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162295_ok]
  decide +kernel
def t125886 : CertTree := (.advance 3 5 t162294)
theorem t125886_ok : checkTreeNode 11 72 11 [1,9,8,7,4,0,6,0,2,3] [] [] t125886 = true := by
  dsimp only [t125886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162294_ok]
  decide +kernel
def t125885 : CertTree := (.advance 3 5 t162293)
theorem t125885_ok : checkTreeNode 11 72 11 [1,8,0,7,4,0,6,10,2,3] [] [] t125885 = true := by
  dsimp only [t125885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162293_ok]
  decide +kernel
def t125884 : CertTree := (.advance 3 5 t162292)
theorem t125884_ok : checkTreeNode 11 72 11 [1,8,0,7,4,10,6,0,2,3] [] [] t125884 = true := by
  dsimp only [t125884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162292_ok]
  decide +kernel
def t125883 : CertTree := (.advance 3 5 t162291)
theorem t125883_ok : checkTreeNode 11 72 11 [1,8,10,7,4,0,6,0,2,3] [] [] t125883 = true := by
  dsimp only [t125883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162291_ok]
  decide +kernel
def t125882 : CertTree := (.advance 3 5 t162290)
theorem t125882_ok : checkTreeNode 11 72 11 [1,8,0,7,4,0,6,0,2,3] [10] [] t125882 = true := by
  dsimp only [t125882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162290_ok]
  decide +kernel
def t125881 : CertTree := (.conflictDup 4 6 7 9)
theorem t125881_ok : checkTreeNode 11 72 11 [1,0,7,9,4,8,6,10,2,3] [] [] t125881 = true := by
  decide +kernel
def t125880 : CertTree := (.conflictDup 0 3 4 7)
theorem t125880_ok : checkTreeNode 11 72 11 [1,10,7,9,4,8,6,0,2,3] [] [] t125880 = true := by
  decide +kernel
def t125879 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t125879_ok : checkTreeNode 11 72 11 [1,0,7,9,4,8,6,0,2,3] [10] [] t125879 = true := by
  decide +kernel
def t125878 : CertTree := (.branch false t162287 [(3,t162288),(7,t162289)])
theorem t125878_ok : checkTreeNode 11 72 11 [1,9,7,0,4,8,6,0,2,3] [] [] t125878 = true := by
  dsimp only [t125878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162287_ok,t162288_ok,t162289_ok]
  decide +kernel
def t125877 : CertTree := (.branch false t162284 [(5,t162285),(7,t162286)])
theorem t125877_ok : checkTreeNode 11 72 11 [1,9,7,8,4,0,6,0,2,3] [] [] t125877 = true := by
  dsimp only [t125877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162284_ok,t162285_ok,t162286_ok]
  decide +kernel
def t125876 : CertTree := (.conflictDup 1 3 7 10)
theorem t125876_ok : checkTreeNode 11 72 11 [1,8,7,0,4,0,6,10,2,3] [] [] t125876 = true := by
  decide +kernel
def t125875 : CertTree := (.conflictDup 0 3 5 7)
theorem t125875_ok : checkTreeNode 11 72 11 [1,8,7,0,4,10,6,0,2,3] [] [] t125875 = true := by
  decide +kernel
def t125874 : CertTree := (.branch false t162281 [(5,t162282),(7,t162283)])
theorem t125874_ok : checkTreeNode 11 72 11 [1,8,7,10,4,0,6,0,2,3] [] [] t125874 = true := by
  dsimp only [t125874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162281_ok,t162282_ok,t162283_ok]
  decide +kernel
def t125873 : CertTree := (.branch false t162277 [(3,t162278),(5,t162279),(7,t162280)])
theorem t125873_ok : checkTreeNode 11 72 11 [1,8,7,0,4,0,6,0,2,3] [10] [] t125873 = true := by
  dsimp only [t125873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162277_ok,t162278_ok,t162279_ok,t162280_ok]
  decide +kernel
def t125872 : CertTree := (.conflictDup 4 6 7 10)
theorem t125872_ok : checkTreeNode 11 72 11 [1,7,0,0,4,10,6,9,2,3] [] [] t125872 = true := by
  decide +kernel
def t125871 : CertTree := (.conflictDup 3 5 7 10)
theorem t125871_ok : checkTreeNode 11 72 11 [1,7,0,10,4,0,6,9,2,3] [] [] t125871 = true := by
  decide +kernel
def t125870 : CertTree := (.conflictDup 1 3 6 9)
theorem t125870_ok : checkTreeNode 11 72 11 [1,7,10,0,4,0,6,9,2,3] [] [] t125870 = true := by
  decide +kernel
def t125869 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t125869_ok : checkTreeNode 11 72 11 [1,7,0,0,4,0,6,9,2,3] [10] [] t125869 = true := by
  decide +kernel
def t125868 : CertTree := (.conflictDup 5 7 7 10)
theorem t125868_ok : checkTreeNode 11 72 11 [1,7,0,0,4,9,6,10,2,3] [] [] t125868 = true := by
  decide +kernel
def t125867 : CertTree := (.branch false t162274 [(2,t162275),(7,t162276)])
theorem t125867_ok : checkTreeNode 11 72 11 [1,7,0,10,4,9,6,0,2,3] [] [] t125867 = true := by
  dsimp only [t125867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162274_ok,t162275_ok,t162276_ok]
  decide +kernel
def t125866 : CertTree := (.branch false t162271 [(3,t162272),(7,t162273)])
theorem t125866_ok : checkTreeNode 11 72 11 [1,7,10,0,4,9,6,0,2,3] [] [] t125866 = true := by
  dsimp only [t125866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162271_ok,t162272_ok,t162273_ok]
  decide +kernel
def t125865 : CertTree := (.branch false t162267 [(2,t162268),(3,t162269),(7,t162270)])
theorem t125865_ok : checkTreeNode 11 72 11 [1,7,0,0,4,9,6,0,2,3] [10] [] t125865 = true := by
  dsimp only [t125865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162267_ok,t162268_ok,t162269_ok,t162270_ok]
  decide +kernel
def t125864 : CertTree := (.branch false t162264 [(2,t162265),(5,t162266)])
theorem t125864_ok : checkTreeNode 11 72 11 [1,7,0,9,4,0,6,10,2,3] [] [] t125864 = true := by
  dsimp only [t125864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162264_ok,t162265_ok,t162266_ok]
  decide +kernel
def t125863 : CertTree := (.branch false t162261 [(2,t162262),(7,t162263)])
theorem t125863_ok : checkTreeNode 11 72 11 [1,7,0,9,4,10,6,0,2,3] [] [] t125863 = true := by
  dsimp only [t125863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162261_ok,t162262_ok,t162263_ok]
  decide +kernel
def t125862 : CertTree := (.branch false t162258 [(5,t162259),(7,t162260)])
theorem t125862_ok : checkTreeNode 11 72 11 [1,7,10,9,4,0,6,0,2,3] [] [] t125862 = true := by
  dsimp only [t125862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162258_ok,t162259_ok,t162260_ok]
  decide +kernel
def t125861 : CertTree := (.branch false t162254 [(2,t162255),(5,t162256),(7,t162257)])
theorem t125861_ok : checkTreeNode 11 72 11 [1,7,0,9,4,0,6,0,2,3] [10] [] t125861 = true := by
  dsimp only [t125861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162254_ok,t162255_ok,t162256_ok,t162257_ok]
  decide +kernel
def t125860 : CertTree := (.conflictDup 1 3 6 8)
theorem t125860_ok : checkTreeNode 11 72 11 [1,7,9,0,4,0,6,10,2,3] [] [] t125860 = true := by
  decide +kernel
def t125859 : CertTree := (.conflictDup 1 3 5 7)
theorem t125859_ok : checkTreeNode 11 72 11 [1,7,9,0,4,10,6,0,2,3] [] [] t125859 = true := by
  decide +kernel
def t125858 : CertTree := (.branch false t162251 [(5,t162252),(7,t162253)])
theorem t125858_ok : checkTreeNode 11 72 11 [1,7,9,10,4,0,6,0,2,3] [] [] t125858 = true := by
  dsimp only [t125858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162251_ok,t162252_ok,t162253_ok]
  decide +kernel
def t125857 : CertTree := (.branch false t162247 [(3,t162248),(5,t162249),(7,t162250)])
theorem t125857_ok : checkTreeNode 11 72 11 [1,7,9,0,4,0,6,0,2,3] [10] [] t125857 = true := by
  dsimp only [t125857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162247_ok,t162248_ok,t162249_ok,t162250_ok]
  decide +kernel
def t125856 : CertTree := (.dual 10000 [(3333,p 0x68c628b1c318818c2),(3334,p 0x63182108)] [])
theorem t125856_ok : checkTreeNode 11 72 11 [1,7,0,0,4,0,6,10,2,3] [9] [] t125856 = true := by
  decide +kernel
def t125855 : CertTree := (.branch false t162243 [(2,t162244),(3,t162245),(7,t162246)])
theorem t125855_ok : checkTreeNode 11 72 11 [1,7,0,0,4,10,6,0,2,3] [9] [] t125855 = true := by
  dsimp only [t125855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162243_ok,t162244_ok,t162245_ok,t162246_ok]
  decide +kernel
def t125854 : CertTree := (.branch false t162239 [(2,t162240),(5,t162241),(7,t162242)])
theorem t125854_ok : checkTreeNode 11 72 11 [1,7,0,10,4,0,6,0,2,3] [9] [] t125854 = true := by
  dsimp only [t125854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162239_ok,t162240_ok,t162241_ok,t162242_ok]
  decide +kernel
def t125853 : CertTree := (.branch false t162235 [(3,t162236),(5,t162237),(7,t162238)])
theorem t125853_ok : checkTreeNode 11 72 11 [1,7,10,0,4,0,6,0,2,3] [9] [] t125853 = true := by
  dsimp only [t125853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162235_ok,t162236_ok,t162237_ok,t162238_ok]
  decide +kernel
def t125852 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t125852_ok : checkTreeNode 11 72 11 [1,7,0,0,4,0,6,0,2,3] [10,9] [] t125852 = true := by
  decide +kernel
def t86927 : CertTree := (.branch false t125909 [(1,t125910),(3,t125911),(5,t125912)])
theorem t86927_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,9,6,2,3] [] [] t86927 = true := by
  dsimp only [t86927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125909_ok,t125910_ok,t125911_ok,t125912_ok]
  decide +kernel
def t86926 : CertTree := (.branch false t125905 [(1,t125906),(3,t125907),(6,t125908)])
theorem t86926_ok : checkTreeNode 11 72 10 [1,0,7,0,4,9,0,6,2,3] [] [] t86926 = true := by
  dsimp only [t86926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125905_ok,t125906_ok,t125907_ok,t125908_ok]
  decide +kernel
def t86925 : CertTree := (.branch false t125901 [(1,t125902),(5,t125903),(6,t125904)])
theorem t86925_ok : checkTreeNode 11 72 10 [1,0,7,9,4,0,0,6,2,3] [] [] t86925 = true := by
  dsimp only [t86925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125901_ok,t125902_ok,t125903_ok,t125904_ok]
  decide +kernel
def t86924 : CertTree := (.advance 0 2 t125900)
theorem t86924_ok : checkTreeNode 11 72 10 [1,9,7,0,4,0,0,6,2,3] [] [] t86924 = true := by
  dsimp only [t86924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125900_ok]
  decide +kernel
def t86923 : CertTree := (.dual 16 [(1,p 0x2a992628d1883162882),(2,p 0x99a318a14840e1082),(1,p 0x1a318a14840a1082)] [])
theorem t86923_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,0,6,2,3] [9] [] t86923 = true := by
  decide +kernel
def t86922 : CertTree := (.branch false t125896 [(1,t125897),(3,t125898),(5,t125899)])
theorem t86922_ok : checkTreeNode 11 72 10 [1,0,8,0,4,0,6,7,2,3] [] [] t86922 = true := by
  dsimp only [t86922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125896_ok,t125897_ok,t125898_ok,t125899_ok]
  decide +kernel
def t86921 : CertTree := (.conflictDup 4 6 7 9)
theorem t86921_ok : checkTreeNode 11 72 10 [1,0,0,8,4,7,6,9,2,3] [] [] t86921 = true := by
  decide +kernel
def t86920 : CertTree := (.conflictDup 2 4 4 7)
theorem t86920_ok : checkTreeNode 11 72 10 [1,0,9,8,4,7,6,0,2,3] [] [] t86920 = true := by
  decide +kernel
def t86919 : CertTree := (.advance 0 2 t125895)
theorem t86919_ok : checkTreeNode 11 72 10 [1,9,0,8,4,7,6,0,2,3] [] [] t86919 = true := by
  dsimp only [t86919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125895_ok]
  decide +kernel
def t86918 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t86918_ok : checkTreeNode 11 72 10 [1,0,0,8,4,7,6,0,2,3] [9] [] t86918 = true := by
  decide +kernel
def t86917 : CertTree := (.conflictDup 4 6 7 9)
theorem t86917_ok : checkTreeNode 11 72 10 [1,0,8,0,4,7,6,9,2,3] [] [] t86917 = true := by
  decide +kernel
def t86916 : CertTree := (.conflictDup 3 5 5 7)
theorem t86916_ok : checkTreeNode 11 72 10 [1,0,8,9,4,7,6,0,2,3] [] [] t86916 = true := by
  decide +kernel
def t86915 : CertTree := (.conflictDup 1 3 4 7)
theorem t86915_ok : checkTreeNode 11 72 10 [1,9,8,0,4,7,6,0,2,3] [] [] t86915 = true := by
  decide +kernel
def t86914 : CertTree := (.dual 5 [(1,p 0xa92838d14830e1882)] [])
theorem t86914_ok : checkTreeNode 11 72 10 [1,0,8,0,4,7,6,0,2,3] [9] [] t86914 = true := by
  decide +kernel
def t86913 : CertTree := (.branch false t125891 [(2,t125892),(3,t125893),(7,t125894)])
theorem t86913_ok : checkTreeNode 11 72 10 [1,8,0,0,4,7,6,0,2,3] [] [] t86913 = true := by
  dsimp only [t86913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125891_ok,t125892_ok,t125893_ok,t125894_ok]
  decide +kernel
def t86912 : CertTree := (.conflictDup 4 6 7 10)
theorem t86912_ok : checkTreeNode 11 72 10 [1,0,0,7,4,9,6,8,2,3] [] [] t86912 = true := by
  decide +kernel
def t86911 : CertTree := (.conflictDup 2 4 6 9)
theorem t86911_ok : checkTreeNode 11 72 10 [1,0,9,7,4,0,6,8,2,3] [] [] t86911 = true := by
  decide +kernel
def t86910 : CertTree := (.conflictDup 0 2 7 9)
theorem t86910_ok : checkTreeNode 11 72 10 [1,9,0,7,4,0,6,8,2,3] [] [] t86910 = true := by
  decide +kernel
def t86909 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t86909_ok : checkTreeNode 11 72 10 [1,0,0,7,4,0,6,8,2,3] [9] [] t86909 = true := by
  decide +kernel
def t86908 : CertTree := (.conflictDup 5 7 7 10)
theorem t86908_ok : checkTreeNode 11 72 10 [1,0,0,7,4,8,6,9,2,3] [] [] t86908 = true := by
  decide +kernel
def t86907 : CertTree := (.branch false t125888 [(1,t125889),(7,t125890)])
theorem t86907_ok : checkTreeNode 11 72 10 [1,0,9,7,4,8,6,0,2,3] [] [] t86907 = true := by
  dsimp only [t86907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125888_ok,t125889_ok,t125890_ok]
  decide +kernel
def t86906 : CertTree := (.advance 0 2 t125887)
theorem t86906_ok : checkTreeNode 11 72 10 [1,9,0,7,4,8,6,0,2,3] [] [] t86906 = true := by
  dsimp only [t86906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125887_ok]
  decide +kernel
def t86905 : CertTree := (.dual 28 [(1,p 0x2a520e290614828941079e3882),(1,p 0x2a520e290614828941079a3082)] [])
theorem t86905_ok : checkTreeNode 11 72 10 [1,0,0,7,4,8,6,0,2,3] [9] [] t86905 = true := by
  decide +kernel
def t86904 : CertTree := (.conflictDup 3 5 7 9)
theorem t86904_ok : checkTreeNode 11 72 10 [1,0,8,7,4,0,6,9,2,3] [] [] t86904 = true := by
  decide +kernel
def t86903 : CertTree := (.conflictDup 2 4 5 7)
theorem t86903_ok : checkTreeNode 11 72 10 [1,0,8,7,4,9,6,0,2,3] [] [] t86903 = true := by
  decide +kernel
def t86902 : CertTree := (.advance 0 2 t125886)
theorem t86902_ok : checkTreeNode 11 72 10 [1,9,8,7,4,0,6,0,2,3] [] [] t86902 = true := by
  dsimp only [t86902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125886_ok]
  decide +kernel
def t86901 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t86901_ok : checkTreeNode 11 72 10 [1,0,8,7,4,0,6,0,2,3] [9] [] t86901 = true := by
  decide +kernel
def t86900 : CertTree := (.branch false t125882 [(2,t125883),(5,t125884),(7,t125885)])
theorem t86900_ok : checkTreeNode 11 72 10 [1,8,0,7,4,0,6,0,2,3] [] [] t86900 = true := by
  dsimp only [t86900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125882_ok,t125883_ok,t125884_ok,t125885_ok]
  decide +kernel
def t86899 : CertTree := (.conflictDup 4 6 7 10)
theorem t86899_ok : checkTreeNode 11 72 10 [1,0,7,0,4,9,6,8,2,3] [] [] t86899 = true := by
  decide +kernel
def t86898 : CertTree := (.conflictDup 3 5 7 10)
theorem t86898_ok : checkTreeNode 11 72 10 [1,0,7,9,4,0,6,8,2,3] [] [] t86898 = true := by
  decide +kernel
def t86897 : CertTree := (.conflictDup 0 2 7 9)
theorem t86897_ok : checkTreeNode 11 72 10 [1,9,7,0,4,0,6,8,2,3] [] [] t86897 = true := by
  decide +kernel
def t86896 : CertTree := (.dual 30 [(1,p 0xa90628f1883162882),(2,p 0x88e628d1483122082),(2,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t86896_ok : checkTreeNode 11 72 10 [1,0,7,0,4,0,6,8,2,3] [9] [] t86896 = true := by
  decide +kernel
def t86895 : CertTree := (.conflictDup 5 7 7 10)
theorem t86895_ok : checkTreeNode 11 72 10 [1,0,7,0,4,8,6,9,2,3] [] [] t86895 = true := by
  decide +kernel
def t86894 : CertTree := (.branch false t125879 [(1,t125880),(7,t125881)])
theorem t86894_ok : checkTreeNode 11 72 10 [1,0,7,9,4,8,6,0,2,3] [] [] t86894 = true := by
  dsimp only [t86894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125879_ok,t125880_ok,t125881_ok]
  decide +kernel
def t86893 : CertTree := (.advance 0 2 t125878)
theorem t86893_ok : checkTreeNode 11 72 10 [1,9,7,0,4,8,6,0,2,3] [] [] t86893 = true := by
  dsimp only [t86893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125878_ok]
  decide +kernel
def t86892 : CertTree := (.dual 5 [(1,p 0xa92838d14830e1882)] [])
theorem t86892_ok : checkTreeNode 11 72 10 [1,0,7,0,4,8,6,0,2,3] [9] [] t86892 = true := by
  decide +kernel
def t86891 : CertTree := (.conflictDup 2 4 6 8)
theorem t86891_ok : checkTreeNode 11 72 10 [1,0,7,8,4,0,6,9,2,3] [] [] t86891 = true := by
  decide +kernel
def t86890 : CertTree := (.conflictDup 2 4 5 7)
theorem t86890_ok : checkTreeNode 11 72 10 [1,0,7,8,4,9,6,0,2,3] [] [] t86890 = true := by
  decide +kernel
def t86889 : CertTree := (.advance 0 2 t125877)
theorem t86889_ok : checkTreeNode 11 72 10 [1,9,7,8,4,0,6,0,2,3] [] [] t86889 = true := by
  dsimp only [t86889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125877_ok]
  decide +kernel
def t86888 : CertTree := (.dual 10002 [(909,p 0x2a520e4c7314398818c3162882),(455,p 0x1529071e318a18c4122082)] [])
theorem t86888_ok : checkTreeNode 11 72 10 [1,0,7,8,4,0,6,0,2,3] [9] [] t86888 = true := by
  decide +kernel
def t86887 : CertTree := (.branch false t125873 [(3,t125874),(5,t125875),(7,t125876)])
theorem t86887_ok : checkTreeNode 11 72 10 [1,8,7,0,4,0,6,0,2,3] [] [] t86887 = true := by
  dsimp only [t86887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125873_ok,t125874_ok,t125875_ok,t125876_ok]
  decide +kernel
def t86886 : CertTree := (.branch false t125869 [(2,t125870),(3,t125871),(5,t125872)])
theorem t86886_ok : checkTreeNode 11 72 10 [1,7,0,0,4,0,6,9,2,3] [] [] t86886 = true := by
  dsimp only [t86886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125869_ok,t125870_ok,t125871_ok,t125872_ok]
  decide +kernel
def t86885 : CertTree := (.branch false t125865 [(2,t125866),(3,t125867),(7,t125868)])
theorem t86885_ok : checkTreeNode 11 72 10 [1,7,0,0,4,9,6,0,2,3] [] [] t86885 = true := by
  dsimp only [t86885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125865_ok,t125866_ok,t125867_ok,t125868_ok]
  decide +kernel
def t86884 : CertTree := (.branch false t125861 [(2,t125862),(5,t125863),(7,t125864)])
theorem t86884_ok : checkTreeNode 11 72 10 [1,7,0,9,4,0,6,0,2,3] [] [] t86884 = true := by
  dsimp only [t86884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125861_ok,t125862_ok,t125863_ok,t125864_ok]
  decide +kernel
def t86883 : CertTree := (.branch false t125857 [(3,t125858),(5,t125859),(7,t125860)])
theorem t86883_ok : checkTreeNode 11 72 10 [1,7,9,0,4,0,6,0,2,3] [] [] t86883 = true := by
  dsimp only [t86883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125857_ok,t125858_ok,t125859_ok,t125860_ok]
  decide +kernel
def t86882 : CertTree := (.branch false t125852 [(2,t125853),(3,t125854),(5,t125855),(7,t125856)])
theorem t86882_ok : checkTreeNode 11 72 10 [1,7,0,0,4,0,6,0,2,3] [9] [] t86882 = true := by
  dsimp only [t86882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125852_ok,t125853_ok,t125854_ok,t125855_ok,t125856_ok]
  decide +kernel
def t52208 : CertTree := (.branch false t86923 [(1,t86924),(3,t86925),(5,t86926),(6,t86927)])
theorem t52208_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,0,6,2,3] [] [] t52208 = true := by
  dsimp only [t52208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86923_ok,t86924_ok,t86925_ok,t86926_ok,t86927_ok]
  decide +kernel
def t52207 : CertTree := (.conflictDup 4 6 7 10)
theorem t52207_ok : checkTreeNode 11 72 9 [1,0,0,0,4,8,6,7,2,3] [] [] t52207 = true := by
  decide +kernel
def t52206 : CertTree := (.conflictDup 3 5 7 10)
theorem t52206_ok : checkTreeNode 11 72 9 [1,0,0,8,4,0,6,7,2,3] [] [] t52206 = true := by
  decide +kernel
def t52205 : CertTree := (.advance 7 9 t86922)
theorem t52205_ok : checkTreeNode 11 72 9 [1,0,8,0,4,0,6,7,2,3] [] [] t52205 = true := by
  dsimp only [t52205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86922_ok]
  decide +kernel
def t52204 : CertTree := (.conflictDup 0 2 7 9)
theorem t52204_ok : checkTreeNode 11 72 9 [1,8,0,0,4,0,6,7,2,3] [] [] t52204 = true := by
  decide +kernel
def t52203 : CertTree := (.dual 30 [(1,p 0x1520c51e6962882),(2,p 0x111cc51a5922082),(2,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t52203_ok : checkTreeNode 11 72 9 [1,0,0,0,4,0,6,7,2,3] [8] [] t52203 = true := by
  decide +kernel
def t52202 : CertTree := (.conflictDup 5 7 7 10)
theorem t52202_ok : checkTreeNode 11 72 9 [1,0,0,0,4,7,6,8,2,3] [] [] t52202 = true := by
  decide +kernel
def t52201 : CertTree := (.branch false t86918 [(1,t86919),(2,t86920),(7,t86921)])
theorem t52201_ok : checkTreeNode 11 72 9 [1,0,0,8,4,7,6,0,2,3] [] [] t52201 = true := by
  dsimp only [t52201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86918_ok,t86919_ok,t86920_ok,t86921_ok]
  decide +kernel
def t52200 : CertTree := (.branch false t86914 [(1,t86915),(3,t86916),(7,t86917)])
theorem t52200_ok : checkTreeNode 11 72 9 [1,0,8,0,4,7,6,0,2,3] [] [] t52200 = true := by
  dsimp only [t52200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86914_ok,t86915_ok,t86916_ok,t86917_ok]
  decide +kernel
def t52199 : CertTree := (.advance 0 2 t86913)
theorem t52199_ok : checkTreeNode 11 72 9 [1,8,0,0,4,7,6,0,2,3] [] [] t52199 = true := by
  dsimp only [t52199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86913_ok]
  decide +kernel
def t52198 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t52198_ok : checkTreeNode 11 72 9 [1,0,0,0,4,7,6,0,2,3] [8] [] t52198 = true := by
  decide +kernel
def t52197 : CertTree := (.branch false t86909 [(1,t86910),(2,t86911),(5,t86912)])
theorem t52197_ok : checkTreeNode 11 72 9 [1,0,0,7,4,0,6,8,2,3] [] [] t52197 = true := by
  dsimp only [t52197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86909_ok,t86910_ok,t86911_ok,t86912_ok]
  decide +kernel
def t52196 : CertTree := (.branch false t86905 [(1,t86906),(2,t86907),(7,t86908)])
theorem t52196_ok : checkTreeNode 11 72 9 [1,0,0,7,4,8,6,0,2,3] [] [] t52196 = true := by
  dsimp only [t52196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86905_ok,t86906_ok,t86907_ok,t86908_ok]
  decide +kernel
def t52195 : CertTree := (.branch false t86901 [(1,t86902),(5,t86903),(7,t86904)])
theorem t52195_ok : checkTreeNode 11 72 9 [1,0,8,7,4,0,6,0,2,3] [] [] t52195 = true := by
  dsimp only [t52195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86901_ok,t86902_ok,t86903_ok,t86904_ok]
  decide +kernel
def t52194 : CertTree := (.advance 0 2 t86900)
theorem t52194_ok : checkTreeNode 11 72 9 [1,8,0,7,4,0,6,0,2,3] [] [] t52194 = true := by
  dsimp only [t52194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86900_ok]
  decide +kernel
def t52193 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628631058e1882),(1666,p 0x631838a1082)] [])
theorem t52193_ok : checkTreeNode 11 72 9 [1,0,0,7,4,0,6,0,2,3] [8] [] t52193 = true := by
  decide +kernel
def t52192 : CertTree := (.branch false t86896 [(1,t86897),(3,t86898),(5,t86899)])
theorem t52192_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,6,8,2,3] [] [] t52192 = true := by
  dsimp only [t52192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86896_ok,t86897_ok,t86898_ok,t86899_ok]
  decide +kernel
def t52191 : CertTree := (.branch false t86892 [(1,t86893),(3,t86894),(7,t86895)])
theorem t52191_ok : checkTreeNode 11 72 9 [1,0,7,0,4,8,6,0,2,3] [] [] t52191 = true := by
  dsimp only [t52191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86892_ok,t86893_ok,t86894_ok,t86895_ok]
  decide +kernel
def t52190 : CertTree := (.branch false t86888 [(1,t86889),(5,t86890),(7,t86891)])
theorem t52190_ok : checkTreeNode 11 72 9 [1,0,7,8,4,0,6,0,2,3] [] [] t52190 = true := by
  dsimp only [t52190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86888_ok,t86889_ok,t86890_ok,t86891_ok]
  decide +kernel
def t52189 : CertTree := (.advance 0 2 t86887)
theorem t52189_ok : checkTreeNode 11 72 9 [1,8,7,0,4,0,6,0,2,3] [] [] t52189 = true := by
  dsimp only [t52189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86887_ok]
  decide +kernel
def t52188 : CertTree := (.dual 10000 [(333,p 0x54a41ca90628f1883162882),(1334,p 0x54941c78e628b14830e1882),(1000,p 0x318c10840a1082)] [])
theorem t52188_ok : checkTreeNode 11 72 9 [1,0,7,0,4,0,6,0,2,3] [8] [] t52188 = true := by
  decide +kernel
def t52187 : CertTree := (.branch false t86882 [(2,t86883),(3,t86884),(5,t86885),(7,t86886)])
theorem t52187_ok : checkTreeNode 11 72 9 [1,7,0,0,4,0,6,0,2,3] [] [] t52187 = true := by
  dsimp only [t52187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86882_ok,t86883_ok,t86884_ok,t86885_ok,t86886_ok]
  decide +kernel
def t26771 : CertTree := (.dual 2 [(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t26771_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,7,6,2,3] [] [] t26771 = true := by
  decide +kernel
def t26770 : CertTree := (.conflictDup 4 6 7 10)
theorem t26770_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,0,6,2,3] [] [] t26770 = true := by
  decide +kernel
def t26769 : CertTree := (.conflictDup 3 5 7 10)
theorem t26769_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,0,6,2,3] [] [] t26769 = true := by
  decide +kernel
def t26768 : CertTree := (.advance 7 9 t52208)
theorem t26768_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,0,6,2,3] [] [] t26768 = true := by
  dsimp only [t26768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52208_ok]
  decide +kernel
def t26767 : CertTree := (.conflictDup 0 2 7 9)
theorem t26767_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,0,6,2,3] [] [] t26767 = true := by
  decide +kernel
def t26766 : CertTree := (.dual 16 [(1,p 0x55324c51a6962882),(2,p 0x4cd18c51638e1082),(1,p 0xd18c51638a1082),(1,p 0x18c6)] [])
theorem t26766_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,0,6,2,3] [7] [] t26766 = true := by
  decide +kernel
def t26765 : CertTree := (.branch false t52203 [(1,t52204),(2,t52205),(3,t52206),(5,t52207)])
theorem t26765_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,6,7,2,3] [] [] t26765 = true := by
  dsimp only [t26765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52203_ok,t52204_ok,t52205_ok,t52206_ok,t52207_ok]
  decide +kernel
def t26764 : CertTree := (.branch false t52198 [(1,t52199),(2,t52200),(3,t52201),(7,t52202)])
theorem t26764_ok : checkTreeNode 11 72 8 [1,0,0,0,4,7,6,0,2,3] [] [] t26764 = true := by
  dsimp only [t26764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52198_ok,t52199_ok,t52200_ok,t52201_ok,t52202_ok]
  decide +kernel
def t26763 : CertTree := (.branch false t52193 [(1,t52194),(2,t52195),(5,t52196),(7,t52197)])
theorem t26763_ok : checkTreeNode 11 72 8 [1,0,0,7,4,0,6,0,2,3] [] [] t26763 = true := by
  dsimp only [t26763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52193_ok,t52194_ok,t52195_ok,t52196_ok,t52197_ok]
  decide +kernel
def t26762 : CertTree := (.branch false t52188 [(1,t52189),(3,t52190),(5,t52191),(7,t52192)])
theorem t26762_ok : checkTreeNode 11 72 8 [1,0,7,0,4,0,6,0,2,3] [] [] t26762 = true := by
  dsimp only [t26762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52188_ok,t52189_ok,t52190_ok,t52191_ok,t52192_ok]
  decide +kernel
def t26761 : CertTree := (.advance 0 2 t52187)
theorem t26761_ok : checkTreeNode 11 72 8 [1,7,0,0,4,0,6,0,2,3] [] [] t26761 = true := by
  dsimp only [t26761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52187_ok]
  decide +kernel
def t26760 : CertTree := (.dual 5 [(1,p 0xa92838f1cc51a58e1882)] [])
theorem t26760_ok : checkTreeNode 11 72 8 [1,0,0,0,4,0,6,0,2,3] [7] [] t26760 = true := by
  decide +kernel
def t11036 : CertTree := (.dual 10000 [(641,p 0x1554a39879e6922082),(256,p 0x153c739869a48e1882),(641,p 0x153c739869648e1882),(513,p 0x153c739869238a1082),(770,p 0x739c59238a1082)] [])
theorem t11036_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,0,2,3] [6] [] t11036 = true := by
  decide +kernel
def t11035 : CertTree := (.branch false t26766 [(1,t26767),(2,t26768),(3,t26769),(5,t26770),(6,t26771)])
theorem t11035_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,0,6,2,3] [] [] t11035 = true := by
  dsimp only [t11035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26766_ok,t26767_ok,t26768_ok,t26769_ok,t26770_ok,t26771_ok]
  decide +kernel
def t11034 : CertTree := (.branch false t26760 [(1,t26761),(2,t26762),(3,t26763),(5,t26764),(7,t26765)])
theorem t11034_ok : checkTreeNode 11 72 7 [1,0,0,0,4,0,6,0,2,3] [] [] t11034 = true := by
  dsimp only [t11034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26760_ok,t26761_ok,t26762_ok,t26763_ok,t26764_ok,t26765_ok]
  decide +kernel
end Pure11L72
