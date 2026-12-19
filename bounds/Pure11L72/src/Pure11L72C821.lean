import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230161 : CertTree := (.conflictDup 0 4 7 9)
theorem t230161_ok : checkTreeNode 11 72 18 [2,1,11,8,10,6,7,17,5,4] [15] [] t230161 = true := by
  decide +kernel
def t230160 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230160_ok : checkTreeNode 11 72 18 [2,1,11,8,10,6,7,0,5,4] [17,15] [] t230160 = true := by
  decide +kernel
def t230159 : CertTree := (.conflictDup 2 5 7 10)
theorem t230159_ok : checkTreeNode 11 72 18 [2,1,11,8,7,6,10,17,5,4] [] [] t230159 = true := by
  decide +kernel
def t230158 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230158_ok : checkTreeNode 11 72 18 [2,1,11,8,7,6,10,0,5,4] [17] [] t230158 = true := by
  decide +kernel
def t229441 : CertTree := (.branch false t230160 [(7,t230161)])
theorem t229441_ok : checkTreeNode 11 72 17 [2,1,11,8,10,6,7,0,5,4] [15] [] t229441 = true := by
  dsimp only [t229441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230160_ok,t230161_ok]
  decide +kernel
def t229440 : CertTree := (.branch false t230158 [(7,t230159)])
theorem t229440_ok : checkTreeNode 11 72 17 [2,1,11,8,7,6,10,0,5,4] [] [] t229440 = true := by
  dsimp only [t229440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230158_ok,t230159_ok]
  decide +kernel
def t229439 : CertTree := (.conflictDup 0 4 7 10)
theorem t229439_ok : checkTreeNode 11 72 17 [2,1,10,12,6,8,7,16,5,4] [] [] t229439 = true := by
  decide +kernel
def t229438 : CertTree := (.dual 1 [] [])
theorem t229438_ok : checkTreeNode 11 72 17 [2,1,10,12,6,8,7,0,5,4] [16] [] t229438 = true := by
  decide +kernel
def t229437 : CertTree := (.conflictDup 0 3 7 10)
theorem t229437_ok : checkTreeNode 11 72 17 [2,1,16,7,6,8,12,10,5,4] [11] [] t229437 = true := by
  decide +kernel
def t229436 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229436_ok : checkTreeNode 11 72 17 [2,1,0,7,6,8,12,10,5,4] [16,11] [] t229436 = true := by
  decide +kernel
def t227559 : CertTree := (.conflictDup 3 6 7 10)
theorem t227559_ok : checkTreeNode 11 72 16 [2,1,11,8,10,6,7,15,5,4] [] [] t227559 = true := by
  decide +kernel
def t227558 : CertTree := (.advance 4 6 t229441)
theorem t227558_ok : checkTreeNode 11 72 16 [2,1,11,8,10,6,7,0,5,4] [15] [] t227558 = true := by
  dsimp only [t227558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229441_ok]
  decide +kernel
def t227557 : CertTree := (.conflictDup 1 3 7 9)
theorem t227557_ok : checkTreeNode 11 72 16 [2,1,15,10,7,6,8,11,5,4] [12] [] t227557 = true := by
  decide +kernel
def t227556 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227556_ok : checkTreeNode 11 72 16 [2,1,0,10,7,6,8,11,5,4] [15,12] [] t227556 = true := by
  decide +kernel
def t227555 : CertTree := (.advance 5 7 t229440)
theorem t227555_ok : checkTreeNode 11 72 16 [2,1,11,8,7,6,10,0,5,4] [] [] t227555 = true := by
  dsimp only [t227555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229440_ok]
  decide +kernel
def t227554 : CertTree := (.branch false t229438 [(7,t229439)])
theorem t227554_ok : checkTreeNode 11 72 16 [2,1,10,12,6,8,7,0,5,4] [] [] t227554 = true := by
  dsimp only [t227554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229438_ok,t229439_ok]
  decide +kernel
def t227553 : CertTree := (.branch false t229436 [(2,t229437)])
theorem t227553_ok : checkTreeNode 11 72 16 [2,1,0,7,6,8,12,10,5,4] [11] [] t227553 = true := by
  dsimp only [t227553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229436_ok,t229437_ok]
  decide +kernel
def t224013 : CertTree := (.branch false t227558 [(7,t227559)])
theorem t224013_ok : checkTreeNode 11 72 15 [2,1,11,8,10,6,7,0,5,4] [] [] t224013 = true := by
  dsimp only [t224013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227558_ok,t227559_ok]
  decide +kernel
def t224012 : CertTree := (.branch false t227556 [(2,t227557)])
theorem t224012_ok : checkTreeNode 11 72 15 [2,1,0,10,7,6,8,11,5,4] [12] [] t224012 = true := by
  dsimp only [t224012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227556_ok,t227557_ok]
  decide +kernel
def t224011 : CertTree := (.advance 3 5 t227555)
theorem t224011_ok : checkTreeNode 11 72 15 [2,1,11,8,7,6,10,0,5,4] [] [] t224011 = true := by
  dsimp only [t224011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227555_ok]
  decide +kernel
def t224010 : CertTree := (.advance 5 7 t227554)
theorem t224010_ok : checkTreeNode 11 72 15 [2,1,10,12,6,8,7,0,5,4] [] [] t224010 = true := by
  dsimp only [t224010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227554_ok]
  decide +kernel
def t224009 : CertTree := (.conflictDup 2 4 7 10)
theorem t224009_ok : checkTreeNode 11 72 15 [2,1,14,7,6,10,8,12,5,4] [11] [] t224009 = true := by
  decide +kernel
def t224008 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224008_ok : checkTreeNode 11 72 15 [2,1,0,7,6,10,8,12,5,4] [14,11] [] t224008 = true := by
  decide +kernel
def t224007 : CertTree := (.advance 7 9 t227553)
theorem t224007_ok : checkTreeNode 11 72 15 [2,1,0,7,6,8,12,10,5,4] [11] [] t224007 = true := by
  dsimp only [t224007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227553_ok]
  decide +kernel
def t215652 : CertTree := (.advance 0 3 t224013)
theorem t215652_ok : checkTreeNode 11 72 14 [2,1,11,8,10,6,7,0,5,4] [] [] t215652 = true := by
  dsimp only [t215652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224013_ok]
  decide +kernel
def t215651 : CertTree := (.advance 5 7 t224012)
theorem t215651_ok : checkTreeNode 11 72 14 [2,1,0,10,7,6,8,11,5,4] [12] [] t215651 = true := by
  dsimp only [t215651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224012_ok]
  decide +kernel
def t215650 : CertTree := (.advance 0 3 t224011)
theorem t215650_ok : checkTreeNode 11 72 14 [2,1,11,8,7,6,10,0,5,4] [] [] t215650 = true := by
  dsimp only [t215650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224011_ok]
  decide +kernel
def t215649 : CertTree := (.advance 4 6 t224010)
theorem t215649_ok : checkTreeNode 11 72 14 [2,1,10,12,6,8,7,0,5,4] [] [] t215649 = true := by
  dsimp only [t215649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224010_ok]
  decide +kernel
def t215648 : CertTree := (.branch false t224008 [(2,t224009)])
theorem t215648_ok : checkTreeNode 11 72 14 [2,1,0,7,6,10,8,12,5,4] [11] [] t215648 = true := by
  dsimp only [t215648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224008_ok,t224009_ok]
  decide +kernel
def t215647 : CertTree := (.advance 4 6 t224007)
theorem t215647_ok : checkTreeNode 11 72 14 [2,1,0,7,6,8,12,10,5,4] [11] [] t215647 = true := by
  dsimp only [t215647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224007_ok]
  decide +kernel
def t198743 : CertTree := (.conflictDup 4 7 7 10)
theorem t198743_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,7,12,5,4] [11] [] t198743 = true := by
  decide +kernel
def t198742 : CertTree := (.conflictDup 1 3 5 7)
theorem t198742_ok : checkTreeNode 11 72 13 [2,1,12,10,8,6,7,0,5,4] [11] [] t198742 = true := by
  decide +kernel
def t198741 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198741_ok : checkTreeNode 11 72 13 [2,1,0,10,8,6,7,0,5,4] [12,11] [] t198741 = true := by
  decide +kernel
def t198740 : CertTree := (.advance 5 7 t215652)
theorem t198740_ok : checkTreeNode 11 72 13 [2,1,11,8,10,6,7,0,5,4] [] [] t198740 = true := by
  dsimp only [t198740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215652_ok]
  decide +kernel
def t198739 : CertTree := (.conflictDup 3 6 6 9)
theorem t198739_ok : checkTreeNode 11 72 13 [2,1,0,8,10,6,7,12,5,4] [11] [] t198739 = true := by
  decide +kernel
def t198738 : CertTree := (.conflictDup 1 3 5 7)
theorem t198738_ok : checkTreeNode 11 72 13 [2,1,12,8,10,6,7,0,5,4] [11] [] t198738 = true := by
  decide +kernel
def t198737 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198737_ok : checkTreeNode 11 72 13 [2,1,0,8,10,6,7,0,5,4] [12,11] [] t198737 = true := by
  decide +kernel
def t198736 : CertTree := (.conflictDup 1 5 5 9)
theorem t198736_ok : checkTreeNode 11 72 13 [2,1,12,10,7,6,8,11,5,4] [] [] t198736 = true := by
  decide +kernel
def t198735 : CertTree := (.advance 4 6 t215651)
theorem t198735_ok : checkTreeNode 11 72 13 [2,1,0,10,7,6,8,11,5,4] [12] [] t198735 = true := by
  dsimp only [t198735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215651_ok]
  decide +kernel
def t198734 : CertTree := (.conflictDup 4 7 7 10)
theorem t198734_ok : checkTreeNode 11 72 13 [2,1,0,10,7,6,8,12,5,4] [11] [] t198734 = true := by
  decide +kernel
def t198733 : CertTree := (.conflictDup 1 3 4 6)
theorem t198733_ok : checkTreeNode 11 72 13 [2,1,12,10,7,6,8,0,5,4] [11] [] t198733 = true := by
  decide +kernel
def t198732 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198732_ok : checkTreeNode 11 72 13 [2,1,0,10,7,6,8,0,5,4] [12,11] [] t198732 = true := by
  decide +kernel
def t198731 : CertTree := (.advance 4 6 t215650)
theorem t198731_ok : checkTreeNode 11 72 13 [2,1,11,8,7,6,10,0,5,4] [] [] t198731 = true := by
  dsimp only [t198731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215650_ok]
  decide +kernel
def t198730 : CertTree := (.conflictDup 3 6 7 10)
theorem t198730_ok : checkTreeNode 11 72 13 [2,1,0,8,7,6,10,12,5,4] [11] [] t198730 = true := by
  decide +kernel
def t198729 : CertTree := (.conflictDup 0 4 4 7)
theorem t198729_ok : checkTreeNode 11 72 13 [2,1,12,8,7,6,10,0,5,4] [11] [] t198729 = true := by
  decide +kernel
def t198728 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198728_ok : checkTreeNode 11 72 13 [2,1,0,8,7,6,10,0,5,4] [12,11] [] t198728 = true := by
  decide +kernel
def t198727 : CertTree := (.conflictDup 3 5 7 9)
theorem t198727_ok : checkTreeNode 11 72 13 [2,1,0,7,10,6,8,12,5,4] [11] [] t198727 = true := by
  decide +kernel
def t198726 : CertTree := (.dual 11 [(1,p 0x54a41c4a0c),(3,p 0x4210)] [])
theorem t198726_ok : checkTreeNode 11 72 13 [2,1,12,7,10,6,8,0,5,4] [11] [] t198726 = true := by
  decide +kernel
def t198725 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198725_ok : checkTreeNode 11 72 13 [2,1,0,7,10,6,8,0,5,4] [12,11] [] t198725 = true := by
  decide +kernel
def t198724 : CertTree := (.conflictDup 2 4 7 9)
theorem t198724_ok : checkTreeNode 11 72 13 [2,1,10,7,0,6,8,12,5,4] [] [] t198724 = true := by
  decide +kernel
def t198723 : CertTree := (.conflictDup 1 4 4 6)
theorem t198723_ok : checkTreeNode 11 72 13 [2,1,10,7,12,6,8,0,5,4] [] [] t198723 = true := by
  decide +kernel
def t198722 : CertTree := (.dual 2 [(1,p 0x44841c294a),(1,p 0x294a)] [])
theorem t198722_ok : checkTreeNode 11 72 13 [2,1,10,7,0,6,8,0,5,4] [12] [] t198722 = true := by
  decide +kernel
def t198721 : CertTree := (.conflictDup 3 6 7 10)
theorem t198721_ok : checkTreeNode 11 72 13 [2,1,0,7,8,6,10,12,5,4] [11] [] t198721 = true := by
  decide +kernel
def t198720 : CertTree := (.conflictDup 0 3 3 5)
theorem t198720_ok : checkTreeNode 11 72 13 [2,1,12,7,8,6,10,0,5,4] [11] [] t198720 = true := by
  decide +kernel
def t198719 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198719_ok : checkTreeNode 11 72 13 [2,1,0,7,8,6,10,0,5,4] [12,11] [] t198719 = true := by
  decide +kernel
def t198718 : CertTree := (.conflictDup 4 7 7 10)
theorem t198718_ok : checkTreeNode 11 72 13 [2,1,0,10,6,8,7,12,5,4] [11] [] t198718 = true := by
  decide +kernel
def t198717 : CertTree := (.conflictDup 0 3 5 7)
theorem t198717_ok : checkTreeNode 11 72 13 [2,1,12,10,6,8,7,0,5,4] [11] [] t198717 = true := by
  decide +kernel
def t198716 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198716_ok : checkTreeNode 11 72 13 [2,1,0,10,6,8,7,0,5,4] [12,11] [] t198716 = true := by
  decide +kernel
def t198715 : CertTree := (.conflictDup 4 7 7 10)
theorem t198715_ok : checkTreeNode 11 72 13 [2,1,10,0,6,8,7,12,5,4] [] [] t198715 = true := by
  decide +kernel
def t198714 : CertTree := (.advance 0 3 t215649)
theorem t198714_ok : checkTreeNode 11 72 13 [2,1,10,12,6,8,7,0,5,4] [] [] t198714 = true := by
  dsimp only [t198714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215649_ok]
  decide +kernel
def t198713 : CertTree := (.dual 2 [(1,p 0x94202108)] [])
theorem t198713_ok : checkTreeNode 11 72 13 [2,1,10,0,6,8,7,0,5,4] [12] [] t198713 = true := by
  decide +kernel
def t198712 : CertTree := (.conflictDup 5 7 7 10)
theorem t198712_ok : checkTreeNode 11 72 13 [2,1,0,8,6,12,7,10,5,4] [11] [] t198712 = true := by
  decide +kernel
def t198711 : CertTree := (.conflictDup 0 3 7 9)
theorem t198711_ok : checkTreeNode 11 72 13 [2,1,12,8,6,0,7,10,5,4] [11] [] t198711 = true := by
  decide +kernel
def t198710 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198710_ok : checkTreeNode 11 72 13 [2,1,0,8,6,0,7,10,5,4] [12,11] [] t198710 = true := by
  decide +kernel
def t198709 : CertTree := (.conflictDup 5 7 7 9)
theorem t198709_ok : checkTreeNode 11 72 13 [2,1,0,8,6,10,7,12,5,4] [11] [] t198709 = true := by
  decide +kernel
def t198708 : CertTree := (.conflictDup 0 4 4 7)
theorem t198708_ok : checkTreeNode 11 72 13 [2,1,12,8,6,10,7,0,5,4] [11] [] t198708 = true := by
  decide +kernel
def t198707 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198707_ok : checkTreeNode 11 72 13 [2,1,0,8,6,10,7,0,5,4] [12,11] [] t198707 = true := by
  decide +kernel
def t198706 : CertTree := (.conflictDup 0 4 7 10)
theorem t198706_ok : checkTreeNode 11 72 13 [2,1,10,8,6,0,7,12,5,4] [] [] t198706 = true := by
  decide +kernel
def t198705 : CertTree := (.conflictDup 1 4 5 7)
theorem t198705_ok : checkTreeNode 11 72 13 [2,1,10,8,6,12,7,0,5,4] [] [] t198705 = true := by
  decide +kernel
def t198704 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t198704_ok : checkTreeNode 11 72 13 [2,1,10,8,6,0,7,0,5,4] [12] [] t198704 = true := by
  decide +kernel
def t198703 : CertTree := (.conflictDup 4 7 7 10)
theorem t198703_ok : checkTreeNode 11 72 13 [2,1,0,10,6,7,8,12,5,4] [11] [] t198703 = true := by
  decide +kernel
def t198702 : CertTree := (.conflictDup 0 3 5 7)
theorem t198702_ok : checkTreeNode 11 72 13 [2,1,12,10,6,7,8,0,5,4] [11] [] t198702 = true := by
  decide +kernel
def t198701 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198701_ok : checkTreeNode 11 72 13 [2,1,0,10,6,7,8,0,5,4] [12,11] [] t198701 = true := by
  decide +kernel
def t198700 : CertTree := (.conflictDup 5 7 7 10)
theorem t198700_ok : checkTreeNode 11 72 13 [2,1,0,8,6,7,12,10,5,4] [11] [] t198700 = true := by
  decide +kernel
def t198699 : CertTree := (.conflictDup 0 3 7 9)
theorem t198699_ok : checkTreeNode 11 72 13 [2,1,12,8,6,7,0,10,5,4] [11] [] t198699 = true := by
  decide +kernel
def t198698 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198698_ok : checkTreeNode 11 72 13 [2,1,0,8,6,7,0,10,5,4] [12,11] [] t198698 = true := by
  decide +kernel
def t198697 : CertTree := (.conflictDup 3 6 7 10)
theorem t198697_ok : checkTreeNode 11 72 13 [2,1,0,8,6,7,10,12,5,4] [11] [] t198697 = true := by
  decide +kernel
def t198696 : CertTree := (.conflictDup 0 4 4 7)
theorem t198696_ok : checkTreeNode 11 72 13 [2,1,12,8,6,7,10,0,5,4] [11] [] t198696 = true := by
  decide +kernel
def t198695 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198695_ok : checkTreeNode 11 72 13 [2,1,0,8,6,7,10,0,5,4] [12,11] [] t198695 = true := by
  decide +kernel
def t198694 : CertTree := (.conflictDup 4 6 6 8)
theorem t198694_ok : checkTreeNode 11 72 13 [2,1,0,7,6,12,8,10,5,4] [11] [] t198694 = true := by
  decide +kernel
def t198693 : CertTree := (.conflictDup 2 4 7 10)
theorem t198693_ok : checkTreeNode 11 72 13 [2,1,12,7,6,0,8,10,5,4] [11] [] t198693 = true := by
  decide +kernel
def t198692 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198692_ok : checkTreeNode 11 72 13 [2,1,0,7,6,0,8,10,5,4] [12,11] [] t198692 = true := by
  decide +kernel
def t198691 : CertTree := (.advance 3 5 t215648)
theorem t198691_ok : checkTreeNode 11 72 13 [2,1,0,7,6,10,8,12,5,4] [11] [] t198691 = true := by
  dsimp only [t198691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215648_ok]
  decide +kernel
def t198690 : CertTree := (.conflictDup 1 3 3 5)
theorem t198690_ok : checkTreeNode 11 72 13 [2,1,12,7,6,10,8,0,5,4] [11] [] t198690 = true := by
  decide +kernel
def t198689 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198689_ok : checkTreeNode 11 72 13 [2,1,0,7,6,10,8,0,5,4] [12,11] [] t198689 = true := by
  decide +kernel
def t198688 : CertTree := (.advance 3 5 t215647)
theorem t198688_ok : checkTreeNode 11 72 13 [2,1,0,7,6,8,12,10,5,4] [11] [] t198688 = true := by
  dsimp only [t198688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215647_ok]
  decide +kernel
def t198687 : CertTree := (.conflictDup 2 4 7 10)
theorem t198687_ok : checkTreeNode 11 72 13 [2,1,12,7,6,8,0,10,5,4] [11] [] t198687 = true := by
  decide +kernel
def t198686 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198686_ok : checkTreeNode 11 72 13 [2,1,0,7,6,8,0,10,5,4] [12,11] [] t198686 = true := by
  decide +kernel
def t198685 : CertTree := (.conflictDup 3 6 7 10)
theorem t198685_ok : checkTreeNode 11 72 13 [2,1,0,7,6,8,10,12,5,4] [11] [] t198685 = true := by
  decide +kernel
def t198684 : CertTree := (.conflictDup 1 3 3 5)
theorem t198684_ok : checkTreeNode 11 72 13 [2,1,12,7,6,8,10,0,5,4] [11] [] t198684 = true := by
  decide +kernel
def t198683 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198683_ok : checkTreeNode 11 72 13 [2,1,0,7,6,8,10,0,5,4] [12,11] [] t198683 = true := by
  decide +kernel
def t171264 : CertTree := (.conflictDup 3 5 5 8)
theorem t171264_ok : checkTreeNode 11 72 12 [2,1,0,10,11,6,8,7,5,4] [] [] t171264 = true := by
  decide +kernel
def t171263 : CertTree := (.conflictDup 1 3 7 9)
theorem t171263_ok : checkTreeNode 11 72 12 [2,1,11,10,0,6,8,7,5,4] [] [] t171263 = true := by
  decide +kernel
def t171262 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t171262_ok : checkTreeNode 11 72 12 [2,1,0,10,0,6,8,7,5,4] [11] [] t171262 = true := by
  decide +kernel
def t171261 : CertTree := (.conflictDup 3 5 6 8)
theorem t171261_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,11,7,5,4] [] [] t171261 = true := by
  decide +kernel
def t171260 : CertTree := (.conflictDup 1 3 7 9)
theorem t171260_ok : checkTreeNode 11 72 12 [2,1,11,10,8,6,0,7,5,4] [] [] t171260 = true := by
  decide +kernel
def t171259 : CertTree := (.dual 3 [(1,p 0x1e39cc1c318818c2)] [])
theorem t171259_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,0,7,5,4] [11] [] t171259 = true := by
  decide +kernel
def t171258 : CertTree := (.conflictDup 3 5 7 10)
theorem t171258_ok : checkTreeNode 11 72 12 [2,1,0,11,8,6,7,10,5,4] [] [] t171258 = true := by
  decide +kernel
def t171257 : CertTree := (.conflictDup 0 3 4 6)
theorem t171257_ok : checkTreeNode 11 72 12 [2,1,11,0,8,6,7,10,5,4] [] [] t171257 = true := by
  decide +kernel
def t171256 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t171256_ok : checkTreeNode 11 72 12 [2,1,0,0,8,6,7,10,5,4] [11] [] t171256 = true := by
  decide +kernel
def t171255 : CertTree := (.conflictDup 3 5 6 8)
theorem t171255_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,7,11,5,4] [] [] t171255 = true := by
  decide +kernel
def t171254 : CertTree := (.conflictDup 2 4 4 7)
theorem t171254_ok : checkTreeNode 11 72 12 [2,1,11,10,8,6,7,0,5,4] [] [] t171254 = true := by
  decide +kernel
def t171253 : CertTree := (.branch false t198741 [(2,t198742),(7,t198743)])
theorem t171253_ok : checkTreeNode 11 72 12 [2,1,0,10,8,6,7,0,5,4] [11] [] t171253 = true := by
  dsimp only [t171253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198741_ok,t198742_ok,t198743_ok]
  decide +kernel
def t171252 : CertTree := (.conflictDup 3 5 7 10)
theorem t171252_ok : checkTreeNode 11 72 12 [2,1,0,8,11,6,7,10,5,4] [] [] t171252 = true := by
  decide +kernel
def t171251 : CertTree := (.conflictDup 2 4 7 10)
theorem t171251_ok : checkTreeNode 11 72 12 [2,1,11,8,0,6,7,10,5,4] [] [] t171251 = true := by
  decide +kernel
def t171250 : CertTree := (.dual 6 [(1,p 0x1e294824418820c2)] [])
theorem t171250_ok : checkTreeNode 11 72 12 [2,1,0,8,0,6,7,10,5,4] [11] [] t171250 = true := by
  decide +kernel
def t171249 : CertTree := (.conflictDup 4 6 7 9)
theorem t171249_ok : checkTreeNode 11 72 12 [2,1,0,8,10,6,7,11,5,4] [] [] t171249 = true := by
  decide +kernel
def t171248 : CertTree := (.advance 1 3 t198740)
theorem t171248_ok : checkTreeNode 11 72 12 [2,1,11,8,10,6,7,0,5,4] [] [] t171248 = true := by
  dsimp only [t171248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198740_ok]
  decide +kernel
def t171247 : CertTree := (.branch false t198737 [(2,t198738),(7,t198739)])
theorem t171247_ok : checkTreeNode 11 72 12 [2,1,0,8,10,6,7,0,5,4] [11] [] t171247 = true := by
  dsimp only [t171247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198737_ok,t198738_ok,t198739_ok]
  decide +kernel
def t171246 : CertTree := (.conflictDup 3 5 6 8)
theorem t171246_ok : checkTreeNode 11 72 12 [2,1,0,11,7,6,8,10,5,4] [] [] t171246 = true := by
  decide +kernel
def t171245 : CertTree := (.conflictDup 0 3 5 7)
theorem t171245_ok : checkTreeNode 11 72 12 [2,1,11,0,7,6,8,10,5,4] [] [] t171245 = true := by
  decide +kernel
def t171244 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t171244_ok : checkTreeNode 11 72 12 [2,1,0,0,7,6,8,10,5,4] [11] [] t171244 = true := by
  decide +kernel
def t171243 : CertTree := (.branch false t198735 [(2,t198736)])
theorem t171243_ok : checkTreeNode 11 72 12 [2,1,0,10,7,6,8,11,5,4] [] [] t171243 = true := by
  dsimp only [t171243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198735_ok,t198736_ok]
  decide +kernel
def t171242 : CertTree := (.conflictDup 0 3 5 7)
theorem t171242_ok : checkTreeNode 11 72 12 [2,1,11,10,7,6,8,0,5,4] [] [] t171242 = true := by
  decide +kernel
def t171241 : CertTree := (.branch false t198732 [(2,t198733),(7,t198734)])
theorem t171241_ok : checkTreeNode 11 72 12 [2,1,0,10,7,6,8,0,5,4] [11] [] t171241 = true := by
  dsimp only [t171241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198732_ok,t198733_ok,t198734_ok]
  decide +kernel
def t171240 : CertTree := (.conflictDup 5 7 7 9)
theorem t171240_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,10,11,5,4] [] [] t171240 = true := by
  decide +kernel
def t171239 : CertTree := (.advance 1 3 t198731)
theorem t171239_ok : checkTreeNode 11 72 12 [2,1,11,8,7,6,10,0,5,4] [] [] t171239 = true := by
  dsimp only [t171239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198731_ok]
  decide +kernel
def t171238 : CertTree := (.branch false t198728 [(2,t198729),(7,t198730)])
theorem t171238_ok : checkTreeNode 11 72 12 [2,1,0,8,7,6,10,0,5,4] [11] [] t171238 = true := by
  dsimp only [t171238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198728_ok,t198729_ok,t198730_ok]
  decide +kernel
def t171237 : CertTree := (.conflictDup 4 6 7 10)
theorem t171237_ok : checkTreeNode 11 72 12 [2,1,0,7,11,6,10,8,5,4] [] [] t171237 = true := by
  decide +kernel
def t171236 : CertTree := (.conflictDup 2 4 6 8)
theorem t171236_ok : checkTreeNode 11 72 12 [2,1,11,7,0,6,10,8,5,4] [] [] t171236 = true := by
  decide +kernel
def t171235 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t171235_ok : checkTreeNode 11 72 12 [2,1,0,7,0,6,10,8,5,4] [11] [] t171235 = true := by
  decide +kernel
def t171234 : CertTree := (.conflictDup 3 5 6 8)
theorem t171234_ok : checkTreeNode 11 72 12 [2,1,0,7,11,6,8,10,5,4] [] [] t171234 = true := by
  decide +kernel
def t171233 : CertTree := (.conflictDup 1 4 7 10)
theorem t171233_ok : checkTreeNode 11 72 12 [2,1,11,7,0,6,8,10,5,4] [] [] t171233 = true := by
  decide +kernel
def t171232 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t171232_ok : checkTreeNode 11 72 12 [2,1,0,7,0,6,8,10,5,4] [11] [] t171232 = true := by
  decide +kernel
def t171231 : CertTree := (.conflictDup 4 6 7 9)
theorem t171231_ok : checkTreeNode 11 72 12 [2,1,0,7,10,6,8,11,5,4] [] [] t171231 = true := by
  decide +kernel
def t171230 : CertTree := (.conflictDup 0 3 5 7)
theorem t171230_ok : checkTreeNode 11 72 12 [2,1,11,7,10,6,8,0,5,4] [] [] t171230 = true := by
  decide +kernel
def t171229 : CertTree := (.branch false t198725 [(2,t198726),(7,t198727)])
theorem t171229_ok : checkTreeNode 11 72 12 [2,1,0,7,10,6,8,0,5,4] [11] [] t171229 = true := by
  dsimp only [t171229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198725_ok,t198726_ok,t198727_ok]
  decide +kernel
def t171228 : CertTree := (.branch false t198722 [(4,t198723),(7,t198724)])
theorem t171228_ok : checkTreeNode 11 72 12 [2,1,10,7,0,6,8,0,5,4] [] [] t171228 = true := by
  dsimp only [t171228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198722_ok,t198723_ok,t198724_ok]
  decide +kernel
def t171227 : CertTree := (.conflictDup 5 7 7 9)
theorem t171227_ok : checkTreeNode 11 72 12 [2,1,0,7,8,6,10,11,5,4] [] [] t171227 = true := by
  decide +kernel
def t171226 : CertTree := (.conflictDup 0 3 4 6)
theorem t171226_ok : checkTreeNode 11 72 12 [2,1,11,7,8,6,10,0,5,4] [] [] t171226 = true := by
  decide +kernel
def t171225 : CertTree := (.branch false t198719 [(2,t198720),(7,t198721)])
theorem t171225_ok : checkTreeNode 11 72 12 [2,1,0,7,8,6,10,0,5,4] [11] [] t171225 = true := by
  dsimp only [t171225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198719_ok,t198720_ok,t198721_ok]
  decide +kernel
def t171224 : CertTree := (.conflictDup 3 5 6 8)
theorem t171224_ok : checkTreeNode 11 72 12 [2,1,0,11,6,8,10,7,5,4] [] [] t171224 = true := by
  decide +kernel
def t171223 : CertTree := (.conflictDup 1 3 7 9)
theorem t171223_ok : checkTreeNode 11 72 12 [2,1,11,0,6,8,10,7,5,4] [] [] t171223 = true := by
  decide +kernel
def t171222 : CertTree := (.dual 10 [(2,p 0xd1c318818c2),(1,p 0xb1c318818c2),(1,p 0x1618c6)] [])
theorem t171222_ok : checkTreeNode 11 72 12 [2,1,0,0,6,8,10,7,5,4] [11] [] t171222 = true := by
  decide +kernel
def t171221 : CertTree := (.conflictDup 4 6 6 8)
theorem t171221_ok : checkTreeNode 11 72 12 [2,1,0,8,6,11,10,7,5,4] [] [] t171221 = true := by
  decide +kernel
def t171220 : CertTree := (.conflictDup 1 3 7 9)
theorem t171220_ok : checkTreeNode 11 72 12 [2,1,11,8,6,0,10,7,5,4] [] [] t171220 = true := by
  decide +kernel
def t171219 : CertTree := (.dual 9999 [(3333,p 0x318c1c318818c2),(3334,p 0x318c)] [])
theorem t171219_ok : checkTreeNode 11 72 12 [2,1,0,8,6,0,10,7,5,4] [11] [] t171219 = true := by
  decide +kernel
def t171218 : CertTree := (.conflictDup 4 6 7 10)
theorem t171218_ok : checkTreeNode 11 72 12 [2,1,0,10,6,11,7,8,5,4] [] [] t171218 = true := by
  decide +kernel
def t171217 : CertTree := (.conflictDup 0 4 6 10)
theorem t171217_ok : checkTreeNode 11 72 12 [2,1,11,10,6,0,7,8,5,4] [] [] t171217 = true := by
  decide +kernel
def t171216 : CertTree := (.dual 4 [(1,p 0x1e398a24318818c2)] [])
theorem t171216_ok : checkTreeNode 11 72 12 [2,1,0,10,6,0,7,8,5,4] [11] [] t171216 = true := by
  decide +kernel
def t171215 : CertTree := (.conflictDup 3 5 7 9)
theorem t171215_ok : checkTreeNode 11 72 12 [2,1,0,10,6,8,7,11,5,4] [] [] t171215 = true := by
  decide +kernel
def t171214 : CertTree := (.conflictDup 2 4 4 7)
theorem t171214_ok : checkTreeNode 11 72 12 [2,1,11,10,6,8,7,0,5,4] [] [] t171214 = true := by
  decide +kernel
def t171213 : CertTree := (.branch false t198716 [(2,t198717),(7,t198718)])
theorem t171213_ok : checkTreeNode 11 72 12 [2,1,0,10,6,8,7,0,5,4] [11] [] t171213 = true := by
  dsimp only [t171213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198716_ok,t198717_ok,t198718_ok]
  decide +kernel
def t171212 : CertTree := (.branch false t198713 [(3,t198714),(7,t198715)])
theorem t171212_ok : checkTreeNode 11 72 12 [2,1,10,0,6,8,7,0,5,4] [] [] t171212 = true := by
  dsimp only [t171212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198713_ok,t198714_ok,t198715_ok]
  decide +kernel
def t171211 : CertTree := (.conflictDup 4 6 6 8)
theorem t171211_ok : checkTreeNode 11 72 12 [2,1,0,8,6,11,7,10,5,4] [] [] t171211 = true := by
  decide +kernel
def t171210 : CertTree := (.conflictDup 2 4 7 10)
theorem t171210_ok : checkTreeNode 11 72 12 [2,1,11,8,6,0,7,10,5,4] [] [] t171210 = true := by
  decide +kernel
def t171209 : CertTree := (.branch false t198710 [(2,t198711),(5,t198712)])
theorem t171209_ok : checkTreeNode 11 72 12 [2,1,0,8,6,0,7,10,5,4] [11] [] t171209 = true := by
  dsimp only [t171209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198710_ok,t198711_ok,t198712_ok]
  decide +kernel
def t171208 : CertTree := (.conflictDup 4 6 7 9)
theorem t171208_ok : checkTreeNode 11 72 12 [2,1,0,8,6,10,7,11,5,4] [] [] t171208 = true := by
  decide +kernel
def t171207 : CertTree := (.conflictDup 0 3 3 5)
theorem t171207_ok : checkTreeNode 11 72 12 [2,1,11,8,6,10,7,0,5,4] [] [] t171207 = true := by
  decide +kernel
def t171206 : CertTree := (.branch false t198707 [(2,t198708),(7,t198709)])
theorem t171206_ok : checkTreeNode 11 72 12 [2,1,0,8,6,10,7,0,5,4] [11] [] t171206 = true := by
  dsimp only [t171206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198707_ok,t198708_ok,t198709_ok]
  decide +kernel
def t171205 : CertTree := (.branch false t198704 [(5,t198705),(7,t198706)])
theorem t171205_ok : checkTreeNode 11 72 12 [2,1,10,8,6,0,7,0,5,4] [] [] t171205 = true := by
  dsimp only [t171205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198704_ok,t198705_ok,t198706_ok]
  decide +kernel
def t171204 : CertTree := (.conflictDup 3 5 7 9)
theorem t171204_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,8,11,5,4] [] [] t171204 = true := by
  decide +kernel
def t171203 : CertTree := (.conflictDup 2 4 4 7)
theorem t171203_ok : checkTreeNode 11 72 12 [2,1,11,10,6,7,8,0,5,4] [] [] t171203 = true := by
  decide +kernel
def t171202 : CertTree := (.branch false t198701 [(2,t198702),(7,t198703)])
theorem t171202_ok : checkTreeNode 11 72 12 [2,1,0,10,6,7,8,0,5,4] [11] [] t171202 = true := by
  dsimp only [t171202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198701_ok,t198702_ok,t198703_ok]
  decide +kernel
def t171201 : CertTree := (.conflictDup 3 6 6 8)
theorem t171201_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,11,10,5,4] [] [] t171201 = true := by
  decide +kernel
def t171200 : CertTree := (.conflictDup 2 4 7 10)
theorem t171200_ok : checkTreeNode 11 72 12 [2,1,11,8,6,7,0,10,5,4] [] [] t171200 = true := by
  decide +kernel
def t171199 : CertTree := (.branch false t198698 [(2,t198699),(6,t198700)])
theorem t171199_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,0,10,5,4] [11] [] t171199 = true := by
  dsimp only [t171199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198698_ok,t198699_ok,t198700_ok]
  decide +kernel
def t171198 : CertTree := (.conflictDup 3 6 6 8)
theorem t171198_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,10,11,5,4] [] [] t171198 = true := by
  decide +kernel
def t171197 : CertTree := (.conflictDup 0 3 3 5)
theorem t171197_ok : checkTreeNode 11 72 12 [2,1,11,8,6,7,10,0,5,4] [] [] t171197 = true := by
  decide +kernel
def t171196 : CertTree := (.branch false t198695 [(2,t198696),(7,t198697)])
theorem t171196_ok : checkTreeNode 11 72 12 [2,1,0,8,6,7,10,0,5,4] [11] [] t171196 = true := by
  dsimp only [t171196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198695_ok,t198696_ok,t198697_ok]
  decide +kernel
def t171195 : CertTree := (.conflictDup 5 7 7 10)
theorem t171195_ok : checkTreeNode 11 72 12 [2,1,0,7,6,11,8,10,5,4] [] [] t171195 = true := by
  decide +kernel
def t171194 : CertTree := (.conflictDup 1 4 7 10)
theorem t171194_ok : checkTreeNode 11 72 12 [2,1,11,7,6,0,8,10,5,4] [] [] t171194 = true := by
  decide +kernel
def t171193 : CertTree := (.branch false t198692 [(2,t198693),(5,t198694)])
theorem t171193_ok : checkTreeNode 11 72 12 [2,1,0,7,6,0,8,10,5,4] [11] [] t171193 = true := by
  dsimp only [t171193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198692_ok,t198693_ok,t198694_ok]
  decide +kernel
def t171192 : CertTree := (.conflictDup 4 6 7 9)
theorem t171192_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,8,11,5,4] [] [] t171192 = true := by
  decide +kernel
def t171191 : CertTree := (.conflictDup 2 4 5 7)
theorem t171191_ok : checkTreeNode 11 72 12 [2,1,11,7,6,10,8,0,5,4] [] [] t171191 = true := by
  decide +kernel
def t171190 : CertTree := (.branch false t198689 [(2,t198690),(7,t198691)])
theorem t171190_ok : checkTreeNode 11 72 12 [2,1,0,7,6,10,8,0,5,4] [11] [] t171190 = true := by
  dsimp only [t171190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198689_ok,t198690_ok,t198691_ok]
  decide +kernel
def t171189 : CertTree := (.conflictDup 5 7 7 10)
theorem t171189_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,11,10,5,4] [] [] t171189 = true := by
  decide +kernel
def t171188 : CertTree := (.conflictDup 1 4 7 10)
theorem t171188_ok : checkTreeNode 11 72 12 [2,1,11,7,6,8,0,10,5,4] [] [] t171188 = true := by
  decide +kernel
def t171187 : CertTree := (.branch false t198686 [(2,t198687),(6,t198688)])
theorem t171187_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,0,10,5,4] [11] [] t171187 = true := by
  dsimp only [t171187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198686_ok,t198687_ok,t198688_ok]
  decide +kernel
def t171186 : CertTree := (.conflictDup 3 6 6 8)
theorem t171186_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,10,11,5,4] [] [] t171186 = true := by
  decide +kernel
def t171185 : CertTree := (.conflictDup 2 4 5 7)
theorem t171185_ok : checkTreeNode 11 72 12 [2,1,11,7,6,8,10,0,5,4] [] [] t171185 = true := by
  decide +kernel
def t171184 : CertTree := (.branch false t198683 [(2,t198684),(7,t198685)])
theorem t171184_ok : checkTreeNode 11 72 12 [2,1,0,7,6,8,10,0,5,4] [11] [] t171184 = true := by
  dsimp only [t171184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198683_ok,t198684_ok,t198685_ok]
  decide +kernel
def t135628 : CertTree := (.conflictDup 4 6 7 10)
theorem t135628_ok : checkTreeNode 11 72 11 [2,1,0,0,10,6,8,7,5,4] [] [] t135628 = true := by
  decide +kernel
def t135627 : CertTree := (.branch false t171262 [(2,t171263),(4,t171264)])
theorem t135627_ok : checkTreeNode 11 72 11 [2,1,0,10,0,6,8,7,5,4] [] [] t135627 = true := by
  dsimp only [t135627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171262_ok,t171263_ok,t171264_ok]
  decide +kernel
def t135626 : CertTree := (.dual 10000 [(3333,p 0x6922106),(3334,p 0x162108)] [])
theorem t135626_ok : checkTreeNode 11 72 11 [2,1,10,0,0,6,8,7,5,4] [] [] t135626 = true := by
  decide +kernel
def t135625 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t135625_ok : checkTreeNode 11 72 11 [2,1,0,0,0,6,8,7,5,4] [10] [] t135625 = true := by
  decide +kernel
def t135624 : CertTree := (.conflictDup 5 7 7 10)
theorem t135624_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,10,7,5,4] [] [] t135624 = true := by
  decide +kernel
def t135623 : CertTree := (.branch false t171259 [(2,t171260),(6,t171261)])
theorem t135623_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,0,7,5,4] [] [] t135623 = true := by
  dsimp only [t135623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171259_ok,t171260_ok,t171261_ok]
  decide +kernel
def t135622 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t135622_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,0,7,5,4] [] [] t135622 = true := by
  decide +kernel
def t135621 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t135621_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,0,7,5,4] [10] [] t135621 = true := by
  decide +kernel
def t135620 : CertTree := (.conflictDup 5 7 7 10)
theorem t135620_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,10,7,5,4] [] [] t135620 = true := by
  decide +kernel
def t135619 : CertTree := (.conflictDup 4 6 7 10)
theorem t135619_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,0,7,5,4] [] [] t135619 = true := by
  decide +kernel
def t135618 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t135618_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,0,7,5,4] [] [] t135618 = true := by
  decide +kernel
def t135617 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t135617_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,0,7,5,4] [10] [] t135617 = true := by
  decide +kernel
def t135616 : CertTree := (.branch false t171256 [(2,t171257),(3,t171258)])
theorem t135616_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,7,10,5,4] [] [] t135616 = true := by
  dsimp only [t135616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171256_ok,t171257_ok,t171258_ok]
  decide +kernel
def t135615 : CertTree := (.branch false t171253 [(2,t171254),(7,t171255)])
theorem t135615_ok : checkTreeNode 11 72 11 [2,1,0,10,8,6,7,0,5,4] [] [] t135615 = true := by
  dsimp only [t135615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171253_ok,t171254_ok,t171255_ok]
  decide +kernel
def t135614 : CertTree := (.conflictDup 0 3 5 7)
theorem t135614_ok : checkTreeNode 11 72 11 [2,1,10,0,8,6,7,0,5,4] [] [] t135614 = true := by
  decide +kernel
def t135613 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t135613_ok : checkTreeNode 11 72 11 [2,1,0,0,8,6,7,0,5,4] [10] [] t135613 = true := by
  decide +kernel
def t135612 : CertTree := (.branch false t171250 [(2,t171251),(4,t171252)])
theorem t135612_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,7,10,5,4] [] [] t135612 = true := by
  dsimp only [t135612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171250_ok,t171251_ok,t171252_ok]
  decide +kernel
def t135611 : CertTree := (.branch false t171247 [(2,t171248),(7,t171249)])
theorem t135611_ok : checkTreeNode 11 72 11 [2,1,0,8,10,6,7,0,5,4] [] [] t135611 = true := by
  dsimp only [t135611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171247_ok,t171248_ok,t171249_ok]
  decide +kernel
def t135610 : CertTree := (.conflictDup 0 3 5 7)
theorem t135610_ok : checkTreeNode 11 72 11 [2,1,10,8,0,6,7,0,5,4] [] [] t135610 = true := by
  decide +kernel
def t135609 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t135609_ok : checkTreeNode 11 72 11 [2,1,0,8,0,6,7,0,5,4] [10] [] t135609 = true := by
  decide +kernel
def t135608 : CertTree := (.branch false t171244 [(2,t171245),(3,t171246)])
theorem t135608_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,8,10,5,4] [] [] t135608 = true := by
  dsimp only [t135608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171244_ok,t171245_ok,t171246_ok]
  decide +kernel
def t135607 : CertTree := (.branch false t171241 [(2,t171242),(7,t171243)])
theorem t135607_ok : checkTreeNode 11 72 11 [2,1,0,10,7,6,8,0,5,4] [] [] t135607 = true := by
  dsimp only [t135607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171241_ok,t171242_ok,t171243_ok]
  decide +kernel
def t135606 : CertTree := (.conflictDup 0 3 4 6)
theorem t135606_ok : checkTreeNode 11 72 11 [2,1,10,0,7,6,8,0,5,4] [] [] t135606 = true := by
  decide +kernel
def t135605 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t135605_ok : checkTreeNode 11 72 11 [2,1,0,0,7,6,8,0,5,4] [10] [] t135605 = true := by
  decide +kernel
def t135604 : CertTree := (.conflictDup 3 5 7 9)
theorem t135604_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,10,5,4] [] [] t135604 = true := by
  decide +kernel
def t135603 : CertTree := (.branch false t171238 [(2,t171239),(7,t171240)])
theorem t135603_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,10,0,5,4] [] [] t135603 = true := by
  dsimp only [t135603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171238_ok,t171239_ok,t171240_ok]
  decide +kernel
def t135602 : CertTree := (.conflictDup 0 3 4 6)
theorem t135602_ok : checkTreeNode 11 72 11 [2,1,10,8,7,6,0,0,5,4] [] [] t135602 = true := by
  decide +kernel
def t135601 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t135601_ok : checkTreeNode 11 72 11 [2,1,0,8,7,6,0,0,5,4] [10] [] t135601 = true := by
  decide +kernel
def t135600 : CertTree := (.branch false t171235 [(2,t171236),(4,t171237)])
theorem t135600_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,10,8,5,4] [] [] t135600 = true := by
  dsimp only [t135600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171235_ok,t171236_ok,t171237_ok]
  decide +kernel
def t135599 : CertTree := (.conflictDup 3 5 7 10)
theorem t135599_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,0,8,5,4] [] [] t135599 = true := by
  decide +kernel
def t135598 : CertTree := (.conflictDup 2 4 7 10)
theorem t135598_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,0,8,5,4] [] [] t135598 = true := by
  decide +kernel
def t135597 : CertTree := (.dual 6 [(1,p 0x1520e61a314824418820c2)] [])
theorem t135597_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,0,8,5,4] [10] [] t135597 = true := by
  decide +kernel
def t135596 : CertTree := (.branch false t171232 [(2,t171233),(4,t171234)])
theorem t135596_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,8,10,5,4] [] [] t135596 = true := by
  dsimp only [t135596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171232_ok,t171233_ok,t171234_ok]
  decide +kernel
def t135595 : CertTree := (.branch false t171229 [(2,t171230),(7,t171231)])
theorem t135595_ok : checkTreeNode 11 72 11 [2,1,0,7,10,6,8,0,5,4] [] [] t135595 = true := by
  dsimp only [t135595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171229_ok,t171230_ok,t171231_ok]
  decide +kernel
def t135594 : CertTree := (.advance 1 3 t171228)
theorem t135594_ok : checkTreeNode 11 72 11 [2,1,10,7,0,6,8,0,5,4] [] [] t135594 = true := by
  dsimp only [t135594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171228_ok]
  decide +kernel
def t135593 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e314824418820c2)] [])
theorem t135593_ok : checkTreeNode 11 72 11 [2,1,0,7,0,6,8,0,5,4] [10] [] t135593 = true := by
  decide +kernel
def t135592 : CertTree := (.conflictDup 3 5 7 9)
theorem t135592_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,10,5,4] [] [] t135592 = true := by
  decide +kernel
def t135591 : CertTree := (.branch false t171225 [(2,t171226),(7,t171227)])
theorem t135591_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,10,0,5,4] [] [] t135591 = true := by
  dsimp only [t135591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171225_ok,t171226_ok,t171227_ok]
  decide +kernel
def t135590 : CertTree := (.dual 2 [(1,p 0x99e39cc)] [])
theorem t135590_ok : checkTreeNode 11 72 11 [2,1,10,7,8,6,0,0,5,4] [] [] t135590 = true := by
  decide +kernel
def t135589 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t135589_ok : checkTreeNode 11 72 11 [2,1,0,7,8,6,0,0,5,4] [10] [] t135589 = true := by
  decide +kernel
def t135588 : CertTree := (.conflictDup 4 6 7 10)
theorem t135588_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,8,7,5,4] [] [] t135588 = true := by
  decide +kernel
def t135587 : CertTree := (.conflictDup 3 5 7 10)
theorem t135587_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,8,7,5,4] [] [] t135587 = true := by
  decide +kernel
def t135586 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t135586_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,8,7,5,4] [] [] t135586 = true := by
  decide +kernel
def t135585 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135585_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,8,7,5,4] [10] [] t135585 = true := by
  decide +kernel
def t135584 : CertTree := (.branch false t171222 [(2,t171223),(3,t171224)])
theorem t135584_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,10,7,5,4] [] [] t135584 = true := by
  dsimp only [t135584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171222_ok,t171223_ok,t171224_ok]
  decide +kernel
def t135583 : CertTree := (.conflictDup 3 5 7 10)
theorem t135583_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,0,7,5,4] [] [] t135583 = true := by
  decide +kernel
def t135582 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t135582_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,0,7,5,4] [] [] t135582 = true := by
  decide +kernel
def t135581 : CertTree := (.dual 10000 [(1667,p 0x111ce60e728d1c318818c2),(1666,p 0x78e730b1c318818c2),(1667,p 0x2108)] [])
theorem t135581_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,0,7,5,4] [10] [] t135581 = true := by
  decide +kernel
def t135580 : CertTree := (.branch false t171219 [(2,t171220),(5,t171221)])
theorem t135580_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,10,7,5,4] [] [] t135580 = true := by
  dsimp only [t135580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171219_ok,t171220_ok,t171221_ok]
  decide +kernel
def t135579 : CertTree := (.conflictDup 4 6 7 10)
theorem t135579_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,0,7,5,4] [] [] t135579 = true := by
  decide +kernel
def t135578 : CertTree := (.dual 2 [(1,p 0x22318c),(1,p 0x318c)] [])
theorem t135578_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,0,7,5,4] [] [] t135578 = true := by
  decide +kernel
def t135577 : CertTree := (.dual 10 [(1,p 0x1544731431882c518828c2),(1,p 0xf34631418c6),(2,p 0x1e318c)] [])
theorem t135577_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,0,7,5,4] [10] [] t135577 = true := by
  decide +kernel
def t135576 : CertTree := (.conflictDup 5 7 7 10)
theorem t135576_ok : checkTreeNode 11 72 11 [2,1,0,0,6,10,7,8,5,4] [] [] t135576 = true := by
  decide +kernel
def t135575 : CertTree := (.branch false t171216 [(2,t171217),(5,t171218)])
theorem t135575_ok : checkTreeNode 11 72 11 [2,1,0,10,6,0,7,8,5,4] [] [] t135575 = true := by
  dsimp only [t135575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171216_ok,t171217_ok,t171218_ok]
  decide +kernel
def t135574 : CertTree := (.conflictDup 0 3 7 9)
theorem t135574_ok : checkTreeNode 11 72 11 [2,1,10,0,6,0,7,8,5,4] [] [] t135574 = true := by
  decide +kernel
def t135573 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t135573_ok : checkTreeNode 11 72 11 [2,1,0,0,6,0,7,8,5,4] [10] [] t135573 = true := by
  decide +kernel
def t135572 : CertTree := (.conflictDup 5 7 7 9)
theorem t135572_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,7,10,5,4] [] [] t135572 = true := by
  decide +kernel
def t135571 : CertTree := (.branch false t171213 [(2,t171214),(7,t171215)])
theorem t135571_ok : checkTreeNode 11 72 11 [2,1,0,10,6,8,7,0,5,4] [] [] t135571 = true := by
  dsimp only [t135571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171213_ok,t171214_ok,t171215_ok]
  decide +kernel
def t135570 : CertTree := (.advance 1 3 t171212)
theorem t135570_ok : checkTreeNode 11 72 11 [2,1,10,0,6,8,7,0,5,4] [] [] t135570 = true := by
  dsimp only [t135570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171212_ok]
  decide +kernel
def t135569 : CertTree := (.dual 9 [(2,p 0xa90838b1c318818c2),(1,p 0x10840b1c318818c2)] [])
theorem t135569_ok : checkTreeNode 11 72 11 [2,1,0,0,6,8,7,0,5,4] [10] [] t135569 = true := by
  decide +kernel
def t135568 : CertTree := (.branch false t171209 [(2,t171210),(5,t171211)])
theorem t135568_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,7,10,5,4] [] [] t135568 = true := by
  dsimp only [t135568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171209_ok,t171210_ok,t171211_ok]
  decide +kernel
def t135567 : CertTree := (.branch false t171206 [(2,t171207),(7,t171208)])
theorem t135567_ok : checkTreeNode 11 72 11 [2,1,0,8,6,10,7,0,5,4] [] [] t135567 = true := by
  dsimp only [t135567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171206_ok,t171207_ok,t171208_ok]
  decide +kernel
def t135566 : CertTree := (.advance 1 3 t171205)
theorem t135566_ok : checkTreeNode 11 72 11 [2,1,10,8,6,0,7,0,5,4] [] [] t135566 = true := by
  dsimp only [t135566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171205_ok]
  decide +kernel
def t135565 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t135565_ok : checkTreeNode 11 72 11 [2,1,0,8,6,0,7,0,5,4] [10] [] t135565 = true := by
  decide +kernel
def t135564 : CertTree := (.conflictDup 5 7 7 9)
theorem t135564_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,8,10,5,4] [] [] t135564 = true := by
  decide +kernel
def t135563 : CertTree := (.branch false t171202 [(2,t171203),(7,t171204)])
theorem t135563_ok : checkTreeNode 11 72 11 [2,1,0,10,6,7,8,0,5,4] [] [] t135563 = true := by
  dsimp only [t135563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171202_ok,t171203_ok,t171204_ok]
  decide +kernel
def t135562 : CertTree := (.conflictDup 0 3 4 6)
theorem t135562_ok : checkTreeNode 11 72 11 [2,1,10,0,6,7,8,0,5,4] [] [] t135562 = true := by
  decide +kernel
def t135561 : CertTree := (.dual 10000 [(1667,p 0xa90838b1c318818c2),(1666,p 0x1284091c318818c2)] [])
theorem t135561_ok : checkTreeNode 11 72 11 [2,1,0,0,6,7,8,0,5,4] [10] [] t135561 = true := by
  decide +kernel
def t135560 : CertTree := (.branch false t171199 [(2,t171200),(6,t171201)])
theorem t135560_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,10,5,4] [] [] t135560 = true := by
  dsimp only [t135560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171199_ok,t171200_ok,t171201_ok]
  decide +kernel
def t135559 : CertTree := (.branch false t171196 [(2,t171197),(7,t171198)])
theorem t135559_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,10,0,5,4] [] [] t135559 = true := by
  dsimp only [t135559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171196_ok,t171197_ok,t171198_ok]
  decide +kernel
def t135558 : CertTree := (.conflictDup 0 3 4 6)
theorem t135558_ok : checkTreeNode 11 72 11 [2,1,10,8,6,7,0,0,5,4] [] [] t135558 = true := by
  decide +kernel
def t135557 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t135557_ok : checkTreeNode 11 72 11 [2,1,0,8,6,7,0,0,5,4] [10] [] t135557 = true := by
  decide +kernel
def t135556 : CertTree := (.branch false t171193 [(2,t171194),(5,t171195)])
theorem t135556_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,8,10,5,4] [] [] t135556 = true := by
  dsimp only [t135556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171193_ok,t171194_ok,t171195_ok]
  decide +kernel
def t135555 : CertTree := (.branch false t171190 [(2,t171191),(7,t171192)])
theorem t135555_ok : checkTreeNode 11 72 11 [2,1,0,7,6,10,8,0,5,4] [] [] t135555 = true := by
  dsimp only [t135555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171190_ok,t171191_ok,t171192_ok]
  decide +kernel
def t135554 : CertTree := (.conflictDup 0 3 3 5)
theorem t135554_ok : checkTreeNode 11 72 11 [2,1,10,7,6,0,8,0,5,4] [] [] t135554 = true := by
  decide +kernel
def t135553 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2)] [])
theorem t135553_ok : checkTreeNode 11 72 11 [2,1,0,7,6,0,8,0,5,4] [10] [] t135553 = true := by
  decide +kernel
def t135552 : CertTree := (.branch false t171187 [(2,t171188),(6,t171189)])
theorem t135552_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,10,5,4] [] [] t135552 = true := by
  dsimp only [t135552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171187_ok,t171188_ok,t171189_ok]
  decide +kernel
def t135551 : CertTree := (.branch false t171184 [(2,t171185),(7,t171186)])
theorem t135551_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,10,0,5,4] [] [] t135551 = true := by
  dsimp only [t135551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171184_ok,t171185_ok,t171186_ok]
  decide +kernel
def t135550 : CertTree := (.conflictDup 0 3 3 5)
theorem t135550_ok : checkTreeNode 11 72 11 [2,1,10,7,6,8,0,0,5,4] [] [] t135550 = true := by
  decide +kernel
def t135549 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t135549_ok : checkTreeNode 11 72 11 [2,1,0,7,6,8,0,0,5,4] [10] [] t135549 = true := by
  decide +kernel
def t96733 : CertTree := (.branch false t135625 [(2,t135626),(3,t135627),(4,t135628)])
theorem t96733_ok : checkTreeNode 11 72 10 [2,1,0,0,0,6,8,7,5,4] [] [] t96733 = true := by
  dsimp only [t96733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135625_ok,t135626_ok,t135627_ok,t135628_ok]
  decide +kernel
def t96732 : CertTree := (.branch false t135621 [(2,t135622),(3,t135623),(6,t135624)])
theorem t96732_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,0,7,5,4] [] [] t96732 = true := by
  dsimp only [t96732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135621_ok,t135622_ok,t135623_ok,t135624_ok]
  decide +kernel
def t96731 : CertTree := (.branch false t135617 [(2,t135618),(4,t135619),(6,t135620)])
theorem t96731_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,0,7,5,4] [] [] t96731 = true := by
  dsimp only [t96731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135617_ok,t135618_ok,t135619_ok,t135620_ok]
  decide +kernel
def t96730 : CertTree := (.branch false t135613 [(2,t135614),(3,t135615),(7,t135616)])
theorem t96730_ok : checkTreeNode 11 72 10 [2,1,0,0,8,6,7,0,5,4] [] [] t96730 = true := by
  dsimp only [t96730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135613_ok,t135614_ok,t135615_ok,t135616_ok]
  decide +kernel
def t96729 : CertTree := (.branch false t135609 [(2,t135610),(4,t135611),(7,t135612)])
theorem t96729_ok : checkTreeNode 11 72 10 [2,1,0,8,0,6,7,0,5,4] [] [] t96729 = true := by
  dsimp only [t96729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135609_ok,t135610_ok,t135611_ok,t135612_ok]
  decide +kernel
def t96728 : CertTree := (.branch false t135605 [(2,t135606),(3,t135607),(7,t135608)])
theorem t96728_ok : checkTreeNode 11 72 10 [2,1,0,0,7,6,8,0,5,4] [] [] t96728 = true := by
  dsimp only [t96728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135605_ok,t135606_ok,t135607_ok,t135608_ok]
  decide +kernel
def t96727 : CertTree := (.branch false t135601 [(2,t135602),(6,t135603),(7,t135604)])
theorem t96727_ok : checkTreeNode 11 72 10 [2,1,0,8,7,6,0,0,5,4] [] [] t96727 = true := by
  dsimp only [t96727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135601_ok,t135602_ok,t135603_ok,t135604_ok]
  decide +kernel
def t96726 : CertTree := (.branch false t135597 [(2,t135598),(4,t135599),(6,t135600)])
theorem t96726_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,0,8,5,4] [] [] t96726 = true := by
  dsimp only [t96726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135597_ok,t135598_ok,t135599_ok,t135600_ok]
  decide +kernel
def t96725 : CertTree := (.branch false t135593 [(2,t135594),(4,t135595),(7,t135596)])
theorem t96725_ok : checkTreeNode 11 72 10 [2,1,0,7,0,6,8,0,5,4] [] [] t96725 = true := by
  dsimp only [t96725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135593_ok,t135594_ok,t135595_ok,t135596_ok]
  decide +kernel
def t96724 : CertTree := (.branch false t135589 [(2,t135590),(6,t135591),(7,t135592)])
theorem t96724_ok : checkTreeNode 11 72 10 [2,1,0,7,8,6,0,0,5,4] [] [] t96724 = true := by
  dsimp only [t96724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135589_ok,t135590_ok,t135591_ok,t135592_ok]
  decide +kernel
def t96723 : CertTree := (.branch false t135585 [(2,t135586),(3,t135587),(5,t135588)])
theorem t96723_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,8,7,5,4] [] [] t96723 = true := by
  dsimp only [t96723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135585_ok,t135586_ok,t135587_ok,t135588_ok]
  decide +kernel
def t96722 : CertTree := (.branch false t135581 [(2,t135582),(3,t135583),(6,t135584)])
theorem t96722_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,0,7,5,4] [] [] t96722 = true := by
  dsimp only [t96722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135581_ok,t135582_ok,t135583_ok,t135584_ok]
  decide +kernel
def t96721 : CertTree := (.branch false t135577 [(2,t135578),(5,t135579),(6,t135580)])
theorem t96721_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,0,7,5,4] [] [] t96721 = true := by
  dsimp only [t96721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135577_ok,t135578_ok,t135579_ok,t135580_ok]
  decide +kernel
def t96720 : CertTree := (.branch false t135573 [(2,t135574),(3,t135575),(5,t135576)])
theorem t96720_ok : checkTreeNode 11 72 10 [2,1,0,0,6,0,7,8,5,4] [] [] t96720 = true := by
  dsimp only [t96720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135573_ok,t135574_ok,t135575_ok,t135576_ok]
  decide +kernel
def t96719 : CertTree := (.branch false t135569 [(2,t135570),(3,t135571),(7,t135572)])
theorem t96719_ok : checkTreeNode 11 72 10 [2,1,0,0,6,8,7,0,5,4] [] [] t96719 = true := by
  dsimp only [t96719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135569_ok,t135570_ok,t135571_ok,t135572_ok]
  decide +kernel
def t96718 : CertTree := (.branch false t135565 [(2,t135566),(5,t135567),(7,t135568)])
theorem t96718_ok : checkTreeNode 11 72 10 [2,1,0,8,6,0,7,0,5,4] [] [] t96718 = true := by
  dsimp only [t96718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135565_ok,t135566_ok,t135567_ok,t135568_ok]
  decide +kernel
def t96717 : CertTree := (.branch false t135561 [(2,t135562),(3,t135563),(7,t135564)])
theorem t96717_ok : checkTreeNode 11 72 10 [2,1,0,0,6,7,8,0,5,4] [] [] t96717 = true := by
  dsimp only [t96717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135561_ok,t135562_ok,t135563_ok,t135564_ok]
  decide +kernel
def t96716 : CertTree := (.branch false t135557 [(2,t135558),(6,t135559),(7,t135560)])
theorem t96716_ok : checkTreeNode 11 72 10 [2,1,0,8,6,7,0,0,5,4] [] [] t96716 = true := by
  dsimp only [t96716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135557_ok,t135558_ok,t135559_ok,t135560_ok]
  decide +kernel
def t96715 : CertTree := (.branch false t135553 [(2,t135554),(5,t135555),(7,t135556)])
theorem t96715_ok : checkTreeNode 11 72 10 [2,1,0,7,6,0,8,0,5,4] [] [] t96715 = true := by
  dsimp only [t96715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135553_ok,t135554_ok,t135555_ok,t135556_ok]
  decide +kernel
def t96714 : CertTree := (.branch false t135549 [(2,t135550),(6,t135551),(7,t135552)])
theorem t96714_ok : checkTreeNode 11 72 10 [2,1,0,7,6,8,0,0,5,4] [] [] t96714 = true := by
  dsimp only [t96714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135549_ok,t135550_ok,t135551_ok,t135552_ok]
  decide +kernel
def t59112 : CertTree := (.advance 8 10 t96733)
theorem t59112_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,8,7,5,4] [] [] t59112 = true := by
  dsimp only [t59112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96733_ok]
  decide +kernel
def t59111 : CertTree := (.advance 8 10 t96732)
theorem t59111_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,0,7,5,4] [] [] t59111 = true := by
  dsimp only [t59111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96732_ok]
  decide +kernel
def t59110 : CertTree := (.advance 8 10 t96731)
theorem t59110_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,0,7,5,4] [] [] t59110 = true := by
  dsimp only [t59110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96731_ok]
  decide +kernel
def t59109 : CertTree := (.conflictDup 1 3 8 10)
theorem t59109_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,0,7,5,4] [] [] t59109 = true := by
  decide +kernel
def t59108 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t59108_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,0,7,5,4] [8] [] t59108 = true := by
  decide +kernel
def t59107 : CertTree := (.conflictDup 5 7 7 9)
theorem t59107_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,8,5,4] [] [] t59107 = true := by
  decide +kernel
def t59106 : CertTree := (.advance 8 10 t96730)
theorem t59106_ok : checkTreeNode 11 72 9 [2,1,0,0,8,6,7,0,5,4] [] [] t59106 = true := by
  dsimp only [t59106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96730_ok]
  decide +kernel
def t59105 : CertTree := (.advance 8 10 t96729)
theorem t59105_ok : checkTreeNode 11 72 9 [2,1,0,8,0,6,7,0,5,4] [] [] t59105 = true := by
  dsimp only [t59105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96729_ok]
  decide +kernel
def t59104 : CertTree := (.conflictDup 1 3 8 10)
theorem t59104_ok : checkTreeNode 11 72 9 [2,1,8,0,0,6,7,0,5,4] [] [] t59104 = true := by
  decide +kernel
def t59103 : CertTree := (.dual 10000 [(3333,p 0x42102c91c318818c2),(6667,p 0x2108162108)] [])
theorem t59103_ok : checkTreeNode 11 72 9 [2,1,0,0,0,6,7,0,5,4] [8] [] t59103 = true := by
  decide +kernel
def t59102 : CertTree := (.conflictDup 4 6 7 9)
theorem t59102_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,8,5,4] [] [] t59102 = true := by
  decide +kernel
def t59101 : CertTree := (.advance 8 10 t96728)
theorem t59101_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,8,0,5,4] [] [] t59101 = true := by
  dsimp only [t59101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96728_ok]
  decide +kernel
def t59100 : CertTree := (.advance 8 10 t96727)
theorem t59100_ok : checkTreeNode 11 72 9 [2,1,0,8,7,6,0,0,5,4] [] [] t59100 = true := by
  dsimp only [t59100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96727_ok]
  decide +kernel
def t59099 : CertTree := (.conflictDup 1 3 8 10)
theorem t59099_ok : checkTreeNode 11 72 9 [2,1,8,0,7,6,0,0,5,4] [] [] t59099 = true := by
  decide +kernel
def t59098 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t59098_ok : checkTreeNode 11 72 9 [2,1,0,0,7,6,0,0,5,4] [8] [] t59098 = true := by
  decide +kernel
def t59097 : CertTree := (.advance 8 10 t96726)
theorem t59097_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,8,5,4] [] [] t59097 = true := by
  dsimp only [t59097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96726_ok]
  decide +kernel
def t59096 : CertTree := (.advance 8 10 t96725)
theorem t59096_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,8,0,5,4] [] [] t59096 = true := by
  dsimp only [t59096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96725_ok]
  decide +kernel
def t59095 : CertTree := (.advance 8 10 t96724)
theorem t59095_ok : checkTreeNode 11 72 9 [2,1,0,7,8,6,0,0,5,4] [] [] t59095 = true := by
  dsimp only [t59095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96724_ok]
  decide +kernel
def t59094 : CertTree := (.conflictDup 1 3 8 10)
theorem t59094_ok : checkTreeNode 11 72 9 [2,1,8,7,0,6,0,0,5,4] [] [] t59094 = true := by
  decide +kernel
def t59093 : CertTree := (.dual 6 [(1,p 0x55320e61e314824418820c2)] [])
theorem t59093_ok : checkTreeNode 11 72 9 [2,1,0,7,0,6,0,0,5,4] [8] [] t59093 = true := by
  decide +kernel
def t59092 : CertTree := (.advance 8 10 t96723)
theorem t59092_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,8,7,5,4] [] [] t59092 = true := by
  dsimp only [t59092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96723_ok]
  decide +kernel
def t59091 : CertTree := (.advance 8 10 t96722)
theorem t59091_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,0,7,5,4] [] [] t59091 = true := by
  dsimp only [t59091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96722_ok]
  decide +kernel
def t59090 : CertTree := (.advance 8 10 t96721)
theorem t59090_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,0,7,5,4] [] [] t59090 = true := by
  dsimp only [t59090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96721_ok]
  decide +kernel
def t59089 : CertTree := (.conflictDup 1 3 8 10)
theorem t59089_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,0,7,5,4] [] [] t59089 = true := by
  decide +kernel
def t59088 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t59088_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,0,7,5,4] [8] [] t59088 = true := by
  decide +kernel
def t59087 : CertTree := (.advance 8 10 t96720)
theorem t59087_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,8,5,4] [] [] t59087 = true := by
  dsimp only [t59087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96720_ok]
  decide +kernel
def t59086 : CertTree := (.advance 8 10 t96719)
theorem t59086_ok : checkTreeNode 11 72 9 [2,1,0,0,6,8,7,0,5,4] [] [] t59086 = true := by
  dsimp only [t59086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96719_ok]
  decide +kernel
def t59085 : CertTree := (.advance 8 10 t96718)
theorem t59085_ok : checkTreeNode 11 72 9 [2,1,0,8,6,0,7,0,5,4] [] [] t59085 = true := by
  dsimp only [t59085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96718_ok]
  decide +kernel
def t59084 : CertTree := (.conflictDup 1 3 8 10)
theorem t59084_ok : checkTreeNode 11 72 9 [2,1,8,0,6,0,7,0,5,4] [] [] t59084 = true := by
  decide +kernel
def t59083 : CertTree := (.dual 10 [(1,p 0x54a41c88e628d2c418820c2),(1,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t59083_ok : checkTreeNode 11 72 9 [2,1,0,0,6,0,7,0,5,4] [8] [] t59083 = true := by
  decide +kernel
def t59082 : CertTree := (.conflictDup 4 6 7 9)
theorem t59082_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,8,5,4] [] [] t59082 = true := by
  decide +kernel
def t59081 : CertTree := (.advance 8 10 t96717)
theorem t59081_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,8,0,5,4] [] [] t59081 = true := by
  dsimp only [t59081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96717_ok]
  decide +kernel
def t59080 : CertTree := (.advance 8 10 t96716)
theorem t59080_ok : checkTreeNode 11 72 9 [2,1,0,8,6,7,0,0,5,4] [] [] t59080 = true := by
  dsimp only [t59080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96716_ok]
  decide +kernel
def t59079 : CertTree := (.conflictDup 1 3 8 10)
theorem t59079_ok : checkTreeNode 11 72 9 [2,1,8,0,6,7,0,0,5,4] [] [] t59079 = true := by
  decide +kernel
def t59078 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t59078_ok : checkTreeNode 11 72 9 [2,1,0,0,6,7,0,0,5,4] [8] [] t59078 = true := by
  decide +kernel
def t59077 : CertTree := (.conflictDup 3 5 7 9)
theorem t59077_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,8,5,4] [] [] t59077 = true := by
  decide +kernel
def t59076 : CertTree := (.advance 8 10 t96715)
theorem t59076_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,8,0,5,4] [] [] t59076 = true := by
  dsimp only [t59076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96715_ok]
  decide +kernel
def t59075 : CertTree := (.advance 8 10 t96714)
theorem t59075_ok : checkTreeNode 11 72 9 [2,1,0,7,6,8,0,0,5,4] [] [] t59075 = true := by
  dsimp only [t59075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96714_ok]
  decide +kernel
def t59074 : CertTree := (.conflictDup 1 3 8 10)
theorem t59074_ok : checkTreeNode 11 72 9 [2,1,8,7,6,0,0,0,5,4] [] [] t59074 = true := by
  decide +kernel
def t59073 : CertTree := (.dual 10002 [(1667,p 0x5533c6314318824418820c2),(1666,p 0x89e318c),(1667,p 0x1e318c)] [])
theorem t59073_ok : checkTreeNode 11 72 9 [2,1,0,7,6,0,0,0,5,4] [8] [] t59073 = true := by
  decide +kernel
def t30083 : CertTree := (.branch false t59108 [(2,t59109),(3,t59110),(4,t59111),(6,t59112)])
theorem t30083_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,7,5,4] [] [] t30083 = true := by
  dsimp only [t30083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59108_ok,t59109_ok,t59110_ok,t59111_ok,t59112_ok]
  decide +kernel
def t30082 : CertTree := (.branch false t59103 [(2,t59104),(3,t59105),(4,t59106),(7,t59107)])
theorem t30082_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,7,0,5,4] [] [] t30082 = true := by
  dsimp only [t30082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59103_ok,t59104_ok,t59105_ok,t59106_ok,t59107_ok]
  decide +kernel
def t30081 : CertTree := (.branch false t59098 [(2,t59099),(3,t59100),(6,t59101),(7,t59102)])
theorem t30081_ok : checkTreeNode 11 72 8 [2,1,0,0,7,6,0,0,5,4] [] [] t30081 = true := by
  dsimp only [t30081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59098_ok,t59099_ok,t59100_ok,t59101_ok,t59102_ok]
  decide +kernel
def t30080 : CertTree := (.branch false t59093 [(2,t59094),(4,t59095),(6,t59096),(7,t59097)])
theorem t30080_ok : checkTreeNode 11 72 8 [2,1,0,7,0,6,0,0,5,4] [] [] t30080 = true := by
  dsimp only [t30080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59093_ok,t59094_ok,t59095_ok,t59096_ok,t59097_ok]
  decide +kernel
def t30079 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t30079_ok : checkTreeNode 11 72 8 [2,1,7,0,0,6,0,0,5,4] [] [] t30079 = true := by
  decide +kernel
def t30078 : CertTree := (.dual 30 [(1,p 0xaaa51cc44f34518828c2),(2,p 0xaaa41cc3cd2c418820c2),(2,p 0xa9e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t30078_ok : checkTreeNode 11 72 8 [2,1,0,0,0,6,0,0,5,4] [7] [] t30078 = true := by
  decide +kernel
def t30077 : CertTree := (.branch false t59088 [(2,t59089),(3,t59090),(5,t59091),(6,t59092)])
theorem t30077_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,7,5,4] [] [] t30077 = true := by
  dsimp only [t30077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59088_ok,t59089_ok,t59090_ok,t59091_ok,t59092_ok]
  decide +kernel
def t30076 : CertTree := (.branch false t59083 [(2,t59084),(3,t59085),(5,t59086),(7,t59087)])
theorem t30076_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,7,0,5,4] [] [] t30076 = true := by
  dsimp only [t30076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59083_ok,t59084_ok,t59085_ok,t59086_ok,t59087_ok]
  decide +kernel
def t30075 : CertTree := (.branch false t59078 [(2,t59079),(3,t59080),(6,t59081),(7,t59082)])
theorem t30075_ok : checkTreeNode 11 72 8 [2,1,0,0,6,7,0,0,5,4] [] [] t30075 = true := by
  dsimp only [t30075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59078_ok,t59079_ok,t59080_ok,t59081_ok,t59082_ok]
  decide +kernel
def t30074 : CertTree := (.branch false t59073 [(2,t59074),(5,t59075),(6,t59076),(7,t59077)])
theorem t30074_ok : checkTreeNode 11 72 8 [2,1,0,7,6,0,0,0,5,4] [] [] t30074 = true := by
  dsimp only [t30074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59073_ok,t59074_ok,t59075_ok,t59076_ok,t59077_ok]
  decide +kernel
def t30073 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t30073_ok : checkTreeNode 11 72 8 [2,1,7,0,6,0,0,0,5,4] [] [] t30073 = true := by
  decide +kernel
def t30072 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t30072_ok : checkTreeNode 11 72 8 [2,1,0,0,6,0,0,0,5,4] [7] [] t30072 = true := by
  decide +kernel
def t12379 : CertTree := (.branch false t30078 [(2,t30079),(3,t30080),(4,t30081),(6,t30082),(7,t30083)])
theorem t12379_ok : checkTreeNode 11 72 7 [2,1,0,0,0,6,0,0,5,4] [] [] t12379 = true := by
  dsimp only [t12379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30078_ok,t30079_ok,t30080_ok,t30081_ok,t30082_ok,t30083_ok]
  decide +kernel
def t12378 : CertTree := (.branch false t30072 [(2,t30073),(3,t30074),(5,t30075),(6,t30076),(7,t30077)])
theorem t12378_ok : checkTreeNode 11 72 7 [2,1,0,0,6,0,0,0,5,4] [] [] t12378 = true := by
  dsimp only [t12378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30072_ok,t30073_ok,t30074_ok,t30075_ok,t30076_ok,t30077_ok]
  decide +kernel
end Pure11L72
