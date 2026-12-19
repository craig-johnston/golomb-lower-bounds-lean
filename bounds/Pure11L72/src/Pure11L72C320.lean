import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228259 : CertTree := (.conflictDup 1 5 6 10)
theorem t228259_ok : checkTreeNode 11 72 16 [6,4,15,1,7,11,13,9,3,2] [] [] t228259 = true := by
  decide +kernel
def t228258 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228258_ok : checkTreeNode 11 72 16 [6,4,0,1,7,11,13,9,3,2] [15] [] t228258 = true := by
  decide +kernel
def t225308 : CertTree := (.conflictDup 2 4 7 10)
theorem t225308_ok : checkTreeNode 11 72 15 [8,4,14,1,6,11,9,10,3,2] [] [] t225308 = true := by
  decide +kernel
def t225307 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225307_ok : checkTreeNode 11 72 15 [8,4,0,1,6,11,9,10,3,2] [14] [] t225307 = true := by
  decide +kernel
def t225306 : CertTree := (.branch false t228258 [(2,t228259)])
theorem t225306_ok : checkTreeNode 11 72 15 [6,4,0,1,7,11,13,9,3,2] [] [] t225306 = true := by
  dsimp only [t225306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228258_ok,t228259_ok]
  decide +kernel
def t219180 : CertTree := (.branch false t225307 [(2,t225308)])
theorem t219180_ok : checkTreeNode 11 72 14 [8,4,0,1,6,11,9,10,3,2] [] [] t219180 = true := by
  dsimp only [t219180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225307_ok,t225308_ok]
  decide +kernel
def t219179 : CertTree := (.conflictDup 4 6 6 8)
theorem t219179_ok : checkTreeNode 11 72 14 [6,4,0,1,7,13,11,9,3,2] [] [] t219179 = true := by
  decide +kernel
def t219178 : CertTree := (.conflictDup 2 4 7 10)
theorem t219178_ok : checkTreeNode 11 72 14 [6,4,13,1,7,0,11,9,3,2] [] [] t219178 = true := by
  decide +kernel
def t219177 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t219177_ok : checkTreeNode 11 72 14 [6,4,0,1,7,0,11,9,3,2] [13] [] t219177 = true := by
  decide +kernel
def t219176 : CertTree := (.advance 7 10 t225306)
theorem t219176_ok : checkTreeNode 11 72 14 [6,4,0,1,7,11,13,9,3,2] [] [] t219176 = true := by
  dsimp only [t219176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225306_ok]
  decide +kernel
def t219175 : CertTree := (.conflictDup 2 4 7 10)
theorem t219175_ok : checkTreeNode 11 72 14 [6,4,13,1,7,11,0,9,3,2] [] [] t219175 = true := by
  decide +kernel
def t219174 : CertTree := (.dual 2 [(1,p 0x20c6)] [])
theorem t219174_ok : checkTreeNode 11 72 14 [6,4,0,1,7,11,0,9,3,2] [13] [] t219174 = true := by
  decide +kernel
def t219173 : CertTree := (.conflictDup 1 3 7 10)
theorem t219173_ok : checkTreeNode 11 72 14 [6,4,13,1,7,11,9,12,3,2] [] [] t219173 = true := by
  decide +kernel
def t219172 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t219172_ok : checkTreeNode 11 72 14 [6,4,0,1,7,11,9,12,3,2] [13] [] t219172 = true := by
  decide +kernel
def t205711 : CertTree := (.conflictDup 4 6 7 10)
theorem t205711_ok : checkTreeNode 11 72 13 [7,4,0,1,9,8,6,12,3,2] [] [] t205711 = true := by
  decide +kernel
def t205710 : CertTree := (.conflictDup 0 3 4 7)
theorem t205710_ok : checkTreeNode 11 72 13 [7,4,12,1,9,8,6,0,3,2] [] [] t205710 = true := by
  decide +kernel
def t205709 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205709_ok : checkTreeNode 11 72 13 [7,4,0,1,9,8,6,0,3,2] [12] [] t205709 = true := by
  decide +kernel
def t205708 : CertTree := (.conflictDup 3 6 6 10)
theorem t205708_ok : checkTreeNode 11 72 13 [7,4,0,1,8,12,6,10,3,2] [] [] t205708 = true := by
  decide +kernel
def t205707 : CertTree := (.conflictDup 2 4 7 9)
theorem t205707_ok : checkTreeNode 11 72 13 [7,4,12,1,8,0,6,10,3,2] [] [] t205707 = true := by
  decide +kernel
def t205706 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205706_ok : checkTreeNode 11 72 13 [7,4,0,1,8,0,6,10,3,2] [12] [] t205706 = true := by
  decide +kernel
def t205705 : CertTree := (.conflictDup 4 6 6 8)
theorem t205705_ok : checkTreeNode 11 72 13 [7,4,0,1,8,10,6,12,3,2] [] [] t205705 = true := by
  decide +kernel
def t205704 : CertTree := (.conflictDup 1 3 5 7)
theorem t205704_ok : checkTreeNode 11 72 13 [7,4,12,1,8,10,6,0,3,2] [] [] t205704 = true := by
  decide +kernel
def t205703 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205703_ok : checkTreeNode 11 72 13 [7,4,0,1,8,10,6,0,3,2] [12] [] t205703 = true := by
  decide +kernel
def t205702 : CertTree := (.conflictDup 4 6 7 9)
theorem t205702_ok : checkTreeNode 11 72 13 [7,4,0,1,9,6,8,12,3,2] [] [] t205702 = true := by
  decide +kernel
def t205701 : CertTree := (.conflictDup 0 3 4 7)
theorem t205701_ok : checkTreeNode 11 72 13 [7,4,12,1,9,6,8,0,3,2] [] [] t205701 = true := by
  decide +kernel
def t205700 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205700_ok : checkTreeNode 11 72 13 [7,4,0,1,9,6,8,0,3,2] [12] [] t205700 = true := by
  decide +kernel
def t205699 : CertTree := (.conflictDup 3 6 7 9)
theorem t205699_ok : checkTreeNode 11 72 13 [7,4,0,1,8,6,10,12,3,2] [] [] t205699 = true := by
  decide +kernel
def t205698 : CertTree := (.conflictDup 1 3 5 7)
theorem t205698_ok : checkTreeNode 11 72 13 [7,4,12,1,8,6,10,0,3,2] [] [] t205698 = true := by
  decide +kernel
def t205697 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205697_ok : checkTreeNode 11 72 13 [7,4,0,1,8,6,10,0,3,2] [12] [] t205697 = true := by
  decide +kernel
def t205696 : CertTree := (.advance 7 9 t219180)
theorem t205696_ok : checkTreeNode 11 72 13 [8,4,0,1,6,11,9,10,3,2] [] [] t205696 = true := by
  dsimp only [t205696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219180_ok]
  decide +kernel
def t205695 : CertTree := (.conflictDup 3 5 7 10)
theorem t205695_ok : checkTreeNode 11 72 13 [6,4,0,1,12,9,7,8,3,2] [] [] t205695 = true := by
  decide +kernel
def t205694 : CertTree := (.conflictDup 2 4 7 10)
theorem t205694_ok : checkTreeNode 11 72 13 [6,4,12,1,0,9,7,8,3,2] [] [] t205694 = true := by
  decide +kernel
def t205693 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205693_ok : checkTreeNode 11 72 13 [6,4,0,1,0,9,7,8,3,2] [12] [] t205693 = true := by
  decide +kernel
def t205692 : CertTree := (.conflictDup 3 6 6 9)
theorem t205692_ok : checkTreeNode 11 72 13 [6,4,0,1,8,12,7,11,3,2] [] [] t205692 = true := by
  decide +kernel
def t205691 : CertTree := (.conflictDup 1 3 7 10)
theorem t205691_ok : checkTreeNode 11 72 13 [6,4,12,1,8,0,7,11,3,2] [] [] t205691 = true := by
  decide +kernel
def t205690 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205690_ok : checkTreeNode 11 72 13 [6,4,0,1,8,0,7,11,3,2] [12] [] t205690 = true := by
  decide +kernel
def t205689 : CertTree := (.conflictDup 4 6 6 8)
theorem t205689_ok : checkTreeNode 11 72 13 [6,4,0,1,8,11,7,12,3,2] [] [] t205689 = true := by
  decide +kernel
def t205688 : CertTree := (.dual 10002 [(1667,p 0x2a520e)] [])
theorem t205688_ok : checkTreeNode 11 72 13 [6,4,12,1,8,11,7,0,3,2] [] [] t205688 = true := by
  decide +kernel
def t205687 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205687_ok : checkTreeNode 11 72 13 [6,4,0,1,8,11,7,0,3,2] [12] [] t205687 = true := by
  decide +kernel
def t205686 : CertTree := (.conflictDup 3 5 7 10)
theorem t205686_ok : checkTreeNode 11 72 13 [6,4,0,1,12,7,9,8,3,2] [] [] t205686 = true := by
  decide +kernel
def t205685 : CertTree := (.conflictDup 2 4 7 10)
theorem t205685_ok : checkTreeNode 11 72 13 [6,4,12,1,0,7,9,8,3,2] [] [] t205685 = true := by
  decide +kernel
def t205684 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t205684_ok : checkTreeNode 11 72 13 [6,4,0,1,0,7,9,8,3,2] [12] [] t205684 = true := by
  decide +kernel
def t205683 : CertTree := (.conflictDup 4 6 7 9)
theorem t205683_ok : checkTreeNode 11 72 13 [6,4,0,1,8,7,11,12,3,2] [] [] t205683 = true := by
  decide +kernel
def t205682 : CertTree := (.conflictDup 1 3 3 6)
theorem t205682_ok : checkTreeNode 11 72 13 [6,4,12,1,8,7,11,0,3,2] [] [] t205682 = true := by
  decide +kernel
def t205681 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205681_ok : checkTreeNode 11 72 13 [6,4,0,1,8,7,11,0,3,2] [12] [] t205681 = true := by
  decide +kernel
def t205680 : CertTree := (.branch false t219177 [(2,t219178),(5,t219179)])
theorem t205680_ok : checkTreeNode 11 72 13 [6,4,0,1,7,0,11,9,3,2] [] [] t205680 = true := by
  dsimp only [t205680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219177_ok,t219178_ok,t219179_ok]
  decide +kernel
def t205679 : CertTree := (.branch false t219174 [(2,t219175),(6,t219176)])
theorem t205679_ok : checkTreeNode 11 72 13 [6,4,0,1,7,11,0,9,3,2] [] [] t205679 = true := by
  dsimp only [t205679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219174_ok,t219175_ok,t219176_ok]
  decide +kernel
def t205678 : CertTree := (.conflictDup 3 6 6 8)
theorem t205678_ok : checkTreeNode 11 72 13 [6,4,0,1,7,12,9,11,3,2] [] [] t205678 = true := by
  decide +kernel
def t205677 : CertTree := (.conflictDup 1 3 7 10)
theorem t205677_ok : checkTreeNode 11 72 13 [6,4,12,1,7,0,9,11,3,2] [] [] t205677 = true := by
  decide +kernel
def t205676 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t205676_ok : checkTreeNode 11 72 13 [6,4,0,1,7,0,9,11,3,2] [12] [] t205676 = true := by
  decide +kernel
def t205675 : CertTree := (.branch false t219172 [(2,t219173)])
theorem t205675_ok : checkTreeNode 11 72 13 [6,4,0,1,7,11,9,12,3,2] [] [] t205675 = true := by
  dsimp only [t205675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219172_ok,t219173_ok]
  decide +kernel
def t205674 : CertTree := (.conflictDup 2 5 5 7)
theorem t205674_ok : checkTreeNode 11 72 13 [6,4,12,1,7,11,9,0,3,2] [] [] t205674 = true := by
  decide +kernel
def t205673 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205673_ok : checkTreeNode 11 72 13 [6,4,0,1,7,11,9,0,3,2] [12] [] t205673 = true := by
  decide +kernel
def t205672 : CertTree := (.conflictDup 3 6 7 10)
theorem t205672_ok : checkTreeNode 11 72 13 [6,4,0,1,7,9,11,12,3,2] [] [] t205672 = true := by
  decide +kernel
def t205671 : CertTree := (.conflictDup 2 5 5 7)
theorem t205671_ok : checkTreeNode 11 72 13 [6,4,12,1,7,9,11,0,3,2] [] [] t205671 = true := by
  decide +kernel
def t205670 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205670_ok : checkTreeNode 11 72 13 [6,4,0,1,7,9,11,0,3,2] [12] [] t205670 = true := by
  decide +kernel
def t180793 : CertTree := (.branch false t205709 [(2,t205710),(7,t205711)])
theorem t180793_ok : checkTreeNode 11 72 12 [7,4,0,1,9,8,6,0,3,2] [] [] t180793 = true := by
  dsimp only [t180793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205709_ok,t205710_ok,t205711_ok]
  decide +kernel
def t180792 : CertTree := (.branch false t205706 [(2,t205707),(5,t205708)])
theorem t180792_ok : checkTreeNode 11 72 12 [7,4,0,1,8,0,6,10,3,2] [] [] t180792 = true := by
  dsimp only [t180792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205706_ok,t205707_ok,t205708_ok]
  decide +kernel
def t180791 : CertTree := (.branch false t205703 [(2,t205704),(7,t205705)])
theorem t180791_ok : checkTreeNode 11 72 12 [7,4,0,1,8,10,6,0,3,2] [] [] t180791 = true := by
  dsimp only [t180791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205703_ok,t205704_ok,t205705_ok]
  decide +kernel
def t180790 : CertTree := (.branch false t205700 [(2,t205701),(7,t205702)])
theorem t180790_ok : checkTreeNode 11 72 12 [7,4,0,1,9,6,8,0,3,2] [] [] t180790 = true := by
  dsimp only [t180790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205700_ok,t205701_ok,t205702_ok]
  decide +kernel
def t180789 : CertTree := (.branch false t205697 [(2,t205698),(7,t205699)])
theorem t180789_ok : checkTreeNode 11 72 12 [7,4,0,1,8,6,10,0,3,2] [] [] t180789 = true := by
  dsimp only [t180789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205697_ok,t205698_ok,t205699_ok]
  decide +kernel
def t180788 : CertTree := (.advance 0 2 t205696)
theorem t180788_ok : checkTreeNode 11 72 12 [8,4,0,1,6,11,9,10,3,2] [] [] t180788 = true := by
  dsimp only [t180788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205696_ok]
  decide +kernel
def t180787 : CertTree := (.conflictDup 1 3 7 10)
theorem t180787_ok : checkTreeNode 11 72 12 [8,4,11,1,6,0,9,10,3,2] [] [] t180787 = true := by
  decide +kernel
def t180786 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180786_ok : checkTreeNode 11 72 12 [8,4,0,1,6,0,9,10,3,2] [11] [] t180786 = true := by
  decide +kernel
def t180785 : CertTree := (.conflictDup 4 6 7 10)
theorem t180785_ok : checkTreeNode 11 72 12 [8,4,0,1,6,10,9,11,3,2] [] [] t180785 = true := by
  decide +kernel
def t180784 : CertTree := (.conflictDup 1 4 4 6)
theorem t180784_ok : checkTreeNode 11 72 12 [8,4,11,1,6,10,9,0,3,2] [] [] t180784 = true := by
  decide +kernel
def t180783 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180783_ok : checkTreeNode 11 72 12 [8,4,0,1,6,10,9,0,3,2] [11] [] t180783 = true := by
  decide +kernel
def t180782 : CertTree := (.conflictDup 3 6 7 10)
theorem t180782_ok : checkTreeNode 11 72 12 [8,4,0,1,6,9,10,11,3,2] [] [] t180782 = true := by
  decide +kernel
def t180781 : CertTree := (.conflictDup 1 3 4 6)
theorem t180781_ok : checkTreeNode 11 72 12 [8,4,11,1,6,9,10,0,3,2] [] [] t180781 = true := by
  decide +kernel
def t180780 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t180780_ok : checkTreeNode 11 72 12 [8,4,0,1,6,9,10,0,3,2] [11] [] t180780 = true := by
  decide +kernel
def t180779 : CertTree := (.branch false t205693 [(2,t205694),(4,t205695)])
theorem t180779_ok : checkTreeNode 11 72 12 [6,4,0,1,0,9,7,8,3,2] [] [] t180779 = true := by
  dsimp only [t180779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205693_ok,t205694_ok,t205695_ok]
  decide +kernel
def t180778 : CertTree := (.conflictDup 3 5 7 9)
theorem t180778_ok : checkTreeNode 11 72 12 [6,4,0,1,11,8,7,9,3,2] [] [] t180778 = true := by
  decide +kernel
def t180777 : CertTree := (.conflictDup 2 4 7 9)
theorem t180777_ok : checkTreeNode 11 72 12 [6,4,11,1,0,8,7,9,3,2] [] [] t180777 = true := by
  decide +kernel
def t180776 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180776_ok : checkTreeNode 11 72 12 [6,4,0,1,0,8,7,9,3,2] [11] [] t180776 = true := by
  decide +kernel
def t180775 : CertTree := (.branch false t205690 [(2,t205691),(5,t205692)])
theorem t180775_ok : checkTreeNode 11 72 12 [6,4,0,1,8,0,7,11,3,2] [] [] t180775 = true := by
  dsimp only [t180775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205690_ok,t205691_ok,t205692_ok]
  decide +kernel
def t180774 : CertTree := (.branch false t205687 [(2,t205688),(7,t205689)])
theorem t180774_ok : checkTreeNode 11 72 12 [6,4,0,1,8,11,7,0,3,2] [] [] t180774 = true := by
  dsimp only [t180774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205687_ok,t205688_ok,t205689_ok]
  decide +kernel
def t180773 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c63143188),(3333,p 0x318c)] [])
theorem t180773_ok : checkTreeNode 11 72 12 [6,4,11,1,8,0,7,0,3,2] [] [] t180773 = true := by
  decide +kernel
def t180772 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180772_ok : checkTreeNode 11 72 12 [6,4,0,1,8,0,7,0,3,2] [11] [] t180772 = true := by
  decide +kernel
def t180771 : CertTree := (.branch false t205684 [(2,t205685),(4,t205686)])
theorem t180771_ok : checkTreeNode 11 72 12 [6,4,0,1,0,7,9,8,3,2] [] [] t180771 = true := by
  dsimp only [t180771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205684_ok,t205685_ok,t205686_ok]
  decide +kernel
def t180770 : CertTree := (.conflictDup 3 5 7 9)
theorem t180770_ok : checkTreeNode 11 72 12 [6,4,0,1,11,7,8,9,3,2] [] [] t180770 = true := by
  decide +kernel
def t180769 : CertTree := (.conflictDup 2 4 7 9)
theorem t180769_ok : checkTreeNode 11 72 12 [6,4,11,1,0,7,8,9,3,2] [] [] t180769 = true := by
  decide +kernel
def t180768 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180768_ok : checkTreeNode 11 72 12 [6,4,0,1,0,7,8,9,3,2] [11] [] t180768 = true := by
  decide +kernel
def t180767 : CertTree := (.conflictDup 3 6 7 10)
theorem t180767_ok : checkTreeNode 11 72 12 [6,4,0,1,8,7,0,11,3,2] [] [] t180767 = true := by
  decide +kernel
def t180766 : CertTree := (.branch false t205681 [(2,t205682),(7,t205683)])
theorem t180766_ok : checkTreeNode 11 72 12 [6,4,0,1,8,7,11,0,3,2] [] [] t180766 = true := by
  dsimp only [t180766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205681_ok,t205682_ok,t205683_ok]
  decide +kernel
def t180765 : CertTree := (.conflictDup 1 3 4 6)
theorem t180765_ok : checkTreeNode 11 72 12 [6,4,11,1,8,7,0,0,3,2] [] [] t180765 = true := by
  decide +kernel
def t180764 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t180764_ok : checkTreeNode 11 72 12 [6,4,0,1,8,7,0,0,3,2] [11] [] t180764 = true := by
  decide +kernel
def t180763 : CertTree := (.advance 7 9 t205680)
theorem t180763_ok : checkTreeNode 11 72 12 [6,4,0,1,7,0,11,9,3,2] [] [] t180763 = true := by
  dsimp only [t180763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205680_ok]
  decide +kernel
def t180762 : CertTree := (.advance 7 9 t205679)
theorem t180762_ok : checkTreeNode 11 72 12 [6,4,0,1,7,11,0,9,3,2] [] [] t180762 = true := by
  dsimp only [t180762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205679_ok]
  decide +kernel
def t180761 : CertTree := (.conflictDup 2 4 7 9)
theorem t180761_ok : checkTreeNode 11 72 12 [6,4,11,1,7,0,0,9,3,2] [] [] t180761 = true := by
  decide +kernel
def t180760 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t180760_ok : checkTreeNode 11 72 12 [6,4,0,1,7,0,0,9,3,2] [11] [] t180760 = true := by
  decide +kernel
def t180759 : CertTree := (.branch false t205676 [(2,t205677),(5,t205678)])
theorem t180759_ok : checkTreeNode 11 72 12 [6,4,0,1,7,0,9,11,3,2] [] [] t180759 = true := by
  dsimp only [t180759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205676_ok,t205677_ok,t205678_ok]
  decide +kernel
def t180758 : CertTree := (.branch false t205673 [(2,t205674),(7,t205675)])
theorem t180758_ok : checkTreeNode 11 72 12 [6,4,0,1,7,11,9,0,3,2] [] [] t180758 = true := by
  dsimp only [t180758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205673_ok,t205674_ok,t205675_ok]
  decide +kernel
def t180757 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c63143188),(3333,p 0x318c)] [])
theorem t180757_ok : checkTreeNode 11 72 12 [6,4,11,1,7,0,9,0,3,2] [] [] t180757 = true := by
  decide +kernel
def t180756 : CertTree := (.dual 9998 [(667,p 0x2a520e4c731439882c518820c2),(666,p 0x2a520e44731439882c418820c2)] [])
theorem t180756_ok : checkTreeNode 11 72 12 [6,4,0,1,7,0,9,0,3,2] [11] [] t180756 = true := by
  decide +kernel
def t180755 : CertTree := (.conflictDup 4 6 7 10)
theorem t180755_ok : checkTreeNode 11 72 12 [6,4,0,1,7,9,0,11,3,2] [] [] t180755 = true := by
  decide +kernel
def t180754 : CertTree := (.branch false t205670 [(2,t205671),(7,t205672)])
theorem t180754_ok : checkTreeNode 11 72 12 [6,4,0,1,7,9,11,0,3,2] [] [] t180754 = true := by
  dsimp only [t180754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205670_ok,t205671_ok,t205672_ok]
  decide +kernel
def t180753 : CertTree := (.conflictDup 1 4 4 6)
theorem t180753_ok : checkTreeNode 11 72 12 [6,4,11,1,7,9,0,0,3,2] [] [] t180753 = true := by
  decide +kernel
def t180752 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t180752_ok : checkTreeNode 11 72 12 [6,4,0,1,7,9,0,0,3,2] [11] [] t180752 = true := by
  decide +kernel
def t147142 : CertTree := (.dual 11 [(1,p 0x1e39482c418820c2),(1,p 0xd18a41220c4)] [])
theorem t147142_ok : checkTreeNode 11 72 11 [8,4,0,1,0,7,10,6,3,2] [] [] t147142 = true := by
  decide +kernel
def t147141 : CertTree := (.conflictDup 3 5 7 10)
theorem t147141_ok : checkTreeNode 11 72 11 [8,4,0,1,10,7,0,6,3,2] [] [] t147141 = true := by
  decide +kernel
def t147140 : CertTree := (.conflictDup 2 4 7 10)
theorem t147140_ok : checkTreeNode 11 72 11 [8,4,10,1,0,7,0,6,3,2] [] [] t147140 = true := by
  decide +kernel
def t147139 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t147139_ok : checkTreeNode 11 72 11 [8,4,0,1,0,7,0,6,3,2] [10] [] t147139 = true := by
  decide +kernel
def t147138 : CertTree := (.advance 0 2 t180793)
theorem t147138_ok : checkTreeNode 11 72 11 [7,4,0,1,9,8,6,0,3,2] [] [] t147138 = true := by
  dsimp only [t147138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180793_ok]
  decide +kernel
def t147137 : CertTree := (.advance 0 2 t180792)
theorem t147137_ok : checkTreeNode 11 72 11 [7,4,0,1,8,0,6,10,3,2] [] [] t147137 = true := by
  dsimp only [t147137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180792_ok]
  decide +kernel
def t147136 : CertTree := (.advance 0 2 t180791)
theorem t147136_ok : checkTreeNode 11 72 11 [7,4,0,1,8,10,6,0,3,2] [] [] t147136 = true := by
  dsimp only [t147136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180791_ok]
  decide +kernel
def t147135 : CertTree := (.conflictDup 0 2 2 4)
theorem t147135_ok : checkTreeNode 11 72 11 [7,4,10,1,8,0,6,0,3,2] [] [] t147135 = true := by
  decide +kernel
def t147134 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147134_ok : checkTreeNode 11 72 11 [7,4,0,1,8,0,6,0,3,2] [10] [] t147134 = true := by
  decide +kernel
def t147133 : CertTree := (.advance 0 2 t180790)
theorem t147133_ok : checkTreeNode 11 72 11 [7,4,0,1,9,6,8,0,3,2] [] [] t147133 = true := by
  dsimp only [t147133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180790_ok]
  decide +kernel
def t147132 : CertTree := (.conflictDup 3 6 7 10)
theorem t147132_ok : checkTreeNode 11 72 11 [7,4,0,1,8,6,0,10,3,2] [] [] t147132 = true := by
  decide +kernel
def t147131 : CertTree := (.advance 0 2 t180789)
theorem t147131_ok : checkTreeNode 11 72 11 [7,4,0,1,8,6,10,0,3,2] [] [] t147131 = true := by
  dsimp only [t147131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180789_ok]
  decide +kernel
def t147130 : CertTree := (.conflictDup 1 3 4 6)
theorem t147130_ok : checkTreeNode 11 72 11 [7,4,10,1,8,6,0,0,3,2] [] [] t147130 = true := by
  decide +kernel
def t147129 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t147129_ok : checkTreeNode 11 72 11 [7,4,0,1,8,6,0,0,3,2] [10] [] t147129 = true := by
  decide +kernel
def t147128 : CertTree := (.branch false t180786 [(2,t180787),(5,t180788)])
theorem t147128_ok : checkTreeNode 11 72 11 [8,4,0,1,6,0,9,10,3,2] [] [] t147128 = true := by
  dsimp only [t147128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180786_ok,t180787_ok,t180788_ok]
  decide +kernel
def t147127 : CertTree := (.branch false t180783 [(2,t180784),(7,t180785)])
theorem t147127_ok : checkTreeNode 11 72 11 [8,4,0,1,6,10,9,0,3,2] [] [] t147127 = true := by
  dsimp only [t147127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180783_ok,t180784_ok,t180785_ok]
  decide +kernel
def t147126 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t147126_ok : checkTreeNode 11 72 11 [8,4,10,1,6,0,9,0,3,2] [] [] t147126 = true := by
  decide +kernel
def t147125 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147125_ok : checkTreeNode 11 72 11 [8,4,0,1,6,0,9,0,3,2] [10] [] t147125 = true := by
  decide +kernel
def t147124 : CertTree := (.conflictDup 4 6 7 10)
theorem t147124_ok : checkTreeNode 11 72 11 [8,4,0,1,6,9,0,10,3,2] [] [] t147124 = true := by
  decide +kernel
def t147123 : CertTree := (.branch false t180780 [(2,t180781),(7,t180782)])
theorem t147123_ok : checkTreeNode 11 72 11 [8,4,0,1,6,9,10,0,3,2] [] [] t147123 = true := by
  dsimp only [t147123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180780_ok,t180781_ok,t180782_ok]
  decide +kernel
def t147122 : CertTree := (.conflictDup 1 4 4 6)
theorem t147122_ok : checkTreeNode 11 72 11 [8,4,10,1,6,9,0,0,3,2] [] [] t147122 = true := by
  decide +kernel
def t147121 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t147121_ok : checkTreeNode 11 72 11 [8,4,0,1,6,9,0,0,3,2] [10] [] t147121 = true := by
  decide +kernel
def t147120 : CertTree := (.advance 7 9 t180779)
theorem t147120_ok : checkTreeNode 11 72 11 [6,4,0,1,0,9,7,8,3,2] [] [] t147120 = true := by
  dsimp only [t147120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180779_ok]
  decide +kernel
def t147119 : CertTree := (.branch false t180776 [(2,t180777),(4,t180778)])
theorem t147119_ok : checkTreeNode 11 72 11 [6,4,0,1,0,8,7,9,3,2] [] [] t147119 = true := by
  dsimp only [t147119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180776_ok,t180777_ok,t180778_ok]
  decide +kernel
def t147118 : CertTree := (.branch false t180772 [(2,t180773),(5,t180774),(7,t180775)])
theorem t147118_ok : checkTreeNode 11 72 11 [6,4,0,1,8,0,7,0,3,2] [] [] t147118 = true := by
  dsimp only [t147118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180772_ok,t180773_ok,t180774_ok,t180775_ok]
  decide +kernel
def t147117 : CertTree := (.advance 7 9 t180771)
theorem t147117_ok : checkTreeNode 11 72 11 [6,4,0,1,0,7,9,8,3,2] [] [] t147117 = true := by
  dsimp only [t147117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180771_ok]
  decide +kernel
def t147116 : CertTree := (.branch false t180768 [(2,t180769),(4,t180770)])
theorem t147116_ok : checkTreeNode 11 72 11 [6,4,0,1,0,7,8,9,3,2] [] [] t147116 = true := by
  dsimp only [t147116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180768_ok,t180769_ok,t180770_ok]
  decide +kernel
def t147115 : CertTree := (.branch false t180764 [(2,t180765),(6,t180766),(7,t180767)])
theorem t147115_ok : checkTreeNode 11 72 11 [6,4,0,1,8,7,0,0,3,2] [] [] t147115 = true := by
  dsimp only [t147115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180764_ok,t180765_ok,t180766_ok,t180767_ok]
  decide +kernel
def t147114 : CertTree := (.branch false t180760 [(2,t180761),(5,t180762),(6,t180763)])
theorem t147114_ok : checkTreeNode 11 72 11 [6,4,0,1,7,0,0,9,3,2] [] [] t147114 = true := by
  dsimp only [t147114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180760_ok,t180761_ok,t180762_ok,t180763_ok]
  decide +kernel
def t147113 : CertTree := (.branch false t180756 [(2,t180757),(5,t180758),(7,t180759)])
theorem t147113_ok : checkTreeNode 11 72 11 [6,4,0,1,7,0,9,0,3,2] [] [] t147113 = true := by
  dsimp only [t147113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180756_ok,t180757_ok,t180758_ok,t180759_ok]
  decide +kernel
def t147112 : CertTree := (.branch false t180752 [(2,t180753),(6,t180754),(7,t180755)])
theorem t147112_ok : checkTreeNode 11 72 11 [6,4,0,1,7,9,0,0,3,2] [] [] t147112 = true := by
  dsimp only [t147112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180752_ok,t180753_ok,t180754_ok,t180755_ok]
  decide +kernel
def t107855 : CertTree := (.branch false t147139 [(2,t147140),(4,t147141),(6,t147142)])
theorem t107855_ok : checkTreeNode 11 72 10 [8,4,0,1,0,7,0,6,3,2] [] [] t107855 = true := by
  dsimp only [t107855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147139_ok,t147140_ok,t147141_ok,t147142_ok]
  decide +kernel
def t107854 : CertTree := (.conflictDup 5 7 7 10)
theorem t107854_ok : checkTreeNode 11 72 10 [7,4,0,1,0,8,6,9,3,2] [] [] t107854 = true := by
  decide +kernel
def t107853 : CertTree := (.advance 3 5 t147138)
theorem t107853_ok : checkTreeNode 11 72 10 [7,4,0,1,9,8,6,0,3,2] [] [] t107853 = true := by
  dsimp only [t107853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147138_ok]
  decide +kernel
def t107852 : CertTree := (.conflictDup 1 4 5 7)
theorem t107852_ok : checkTreeNode 11 72 10 [7,4,9,1,0,8,6,0,3,2] [] [] t107852 = true := by
  decide +kernel
def t107851 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107851_ok : checkTreeNode 11 72 10 [7,4,0,1,0,8,6,0,3,2] [9] [] t107851 = true := by
  decide +kernel
def t107850 : CertTree := (.branch false t147134 [(2,t147135),(5,t147136),(7,t147137)])
theorem t107850_ok : checkTreeNode 11 72 10 [7,4,0,1,8,0,6,0,3,2] [] [] t107850 = true := by
  dsimp only [t107850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147134_ok,t147135_ok,t147136_ok,t147137_ok]
  decide +kernel
def t107849 : CertTree := (.conflictDup 5 7 7 10)
theorem t107849_ok : checkTreeNode 11 72 10 [7,4,0,1,0,6,8,9,3,2] [] [] t107849 = true := by
  decide +kernel
def t107848 : CertTree := (.advance 3 5 t147133)
theorem t107848_ok : checkTreeNode 11 72 10 [7,4,0,1,9,6,8,0,3,2] [] [] t107848 = true := by
  dsimp only [t107848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147133_ok]
  decide +kernel
def t107847 : CertTree := (.conflictDup 1 4 5 7)
theorem t107847_ok : checkTreeNode 11 72 10 [7,4,9,1,0,6,8,0,3,2] [] [] t107847 = true := by
  decide +kernel
def t107846 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107846_ok : checkTreeNode 11 72 10 [7,4,0,1,0,6,8,0,3,2] [9] [] t107846 = true := by
  decide +kernel
def t107845 : CertTree := (.branch false t147129 [(2,t147130),(6,t147131),(7,t147132)])
theorem t107845_ok : checkTreeNode 11 72 10 [7,4,0,1,8,6,0,0,3,2] [] [] t107845 = true := by
  dsimp only [t107845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147129_ok,t147130_ok,t147131_ok,t147132_ok]
  decide +kernel
def t107844 : CertTree := (.conflictDup 0 2 7 9)
theorem t107844_ok : checkTreeNode 11 72 10 [8,4,0,1,6,0,0,9,3,2] [] [] t107844 = true := by
  decide +kernel
def t107843 : CertTree := (.branch false t147125 [(2,t147126),(5,t147127),(7,t147128)])
theorem t107843_ok : checkTreeNode 11 72 10 [8,4,0,1,6,0,9,0,3,2] [] [] t107843 = true := by
  dsimp only [t107843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147125_ok,t147126_ok,t147127_ok,t147128_ok]
  decide +kernel
def t107842 : CertTree := (.branch false t147121 [(2,t147122),(6,t147123),(7,t147124)])
theorem t107842_ok : checkTreeNode 11 72 10 [8,4,0,1,6,9,0,0,3,2] [] [] t107842 = true := by
  dsimp only [t107842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147121_ok,t147122_ok,t147123_ok,t147124_ok]
  decide +kernel
def t107841 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t107841_ok : checkTreeNode 11 72 10 [8,4,9,1,6,0,0,0,3,2] [] [] t107841 = true := by
  decide +kernel
def t107840 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107840_ok : checkTreeNode 11 72 10 [8,4,0,1,6,0,0,0,3,2] [9] [] t107840 = true := by
  decide +kernel
def t107839 : CertTree := (.advance 0 2 t147120)
theorem t107839_ok : checkTreeNode 11 72 10 [6,4,0,1,0,9,7,8,3,2] [] [] t107839 = true := by
  dsimp only [t107839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147120_ok]
  decide +kernel
def t107838 : CertTree := (.conflictDup 0 2 3 5)
theorem t107838_ok : checkTreeNode 11 72 10 [6,4,0,1,9,0,7,8,3,2] [] [] t107838 = true := by
  decide +kernel
def t107837 : CertTree := (.conflictDup 1 3 7 10)
theorem t107837_ok : checkTreeNode 11 72 10 [6,4,9,1,0,0,7,8,3,2] [] [] t107837 = true := by
  decide +kernel
def t107836 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t107836_ok : checkTreeNode 11 72 10 [6,4,0,1,0,0,7,8,3,2] [9] [] t107836 = true := by
  decide +kernel
def t107835 : CertTree := (.advance 0 2 t147119)
theorem t107835_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,7,9,3,2] [] [] t107835 = true := by
  dsimp only [t107835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147119_ok]
  decide +kernel
def t107834 : CertTree := (.conflictDup 0 2 3 5)
theorem t107834_ok : checkTreeNode 11 72 10 [6,4,0,1,9,8,7,0,3,2] [] [] t107834 = true := by
  decide +kernel
def t107833 : CertTree := (.conflictDup 0 2 2 4)
theorem t107833_ok : checkTreeNode 11 72 10 [6,4,9,1,0,8,7,0,3,2] [] [] t107833 = true := by
  decide +kernel
def t107832 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107832_ok : checkTreeNode 11 72 10 [6,4,0,1,0,8,7,0,3,2] [9] [] t107832 = true := by
  decide +kernel
def t107831 : CertTree := (.advance 0 2 t147118)
theorem t107831_ok : checkTreeNode 11 72 10 [6,4,0,1,8,0,7,0,3,2] [] [] t107831 = true := by
  dsimp only [t107831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147118_ok]
  decide +kernel
def t107830 : CertTree := (.advance 0 2 t147117)
theorem t107830_ok : checkTreeNode 11 72 10 [6,4,0,1,0,7,9,8,3,2] [] [] t107830 = true := by
  dsimp only [t107830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147117_ok]
  decide +kernel
def t107829 : CertTree := (.conflictDup 0 2 3 5)
theorem t107829_ok : checkTreeNode 11 72 10 [6,4,0,1,9,7,0,8,3,2] [] [] t107829 = true := by
  decide +kernel
def t107828 : CertTree := (.conflictDup 1 3 7 10)
theorem t107828_ok : checkTreeNode 11 72 10 [6,4,9,1,0,7,0,8,3,2] [] [] t107828 = true := by
  decide +kernel
def t107827 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107827_ok : checkTreeNode 11 72 10 [6,4,0,1,0,7,0,8,3,2] [9] [] t107827 = true := by
  decide +kernel
def t107826 : CertTree := (.advance 0 2 t147116)
theorem t107826_ok : checkTreeNode 11 72 10 [6,4,0,1,0,7,8,9,3,2] [] [] t107826 = true := by
  dsimp only [t107826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147116_ok]
  decide +kernel
def t107825 : CertTree := (.conflictDup 0 2 3 5)
theorem t107825_ok : checkTreeNode 11 72 10 [6,4,0,1,9,7,8,0,3,2] [] [] t107825 = true := by
  decide +kernel
def t107824 : CertTree := (.conflictDup 0 2 2 4)
theorem t107824_ok : checkTreeNode 11 72 10 [6,4,9,1,0,7,8,0,3,2] [] [] t107824 = true := by
  decide +kernel
def t107823 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t107823_ok : checkTreeNode 11 72 10 [6,4,0,1,0,7,8,0,3,2] [9] [] t107823 = true := by
  decide +kernel
def t107822 : CertTree := (.advance 0 2 t147115)
theorem t107822_ok : checkTreeNode 11 72 10 [6,4,0,1,8,7,0,0,3,2] [] [] t107822 = true := by
  dsimp only [t107822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147115_ok]
  decide +kernel
def t107821 : CertTree := (.advance 0 2 t147114)
theorem t107821_ok : checkTreeNode 11 72 10 [6,4,0,1,7,0,0,9,3,2] [] [] t107821 = true := by
  dsimp only [t107821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147114_ok]
  decide +kernel
def t107820 : CertTree := (.advance 0 2 t147113)
theorem t107820_ok : checkTreeNode 11 72 10 [6,4,0,1,7,0,9,0,3,2] [] [] t107820 = true := by
  dsimp only [t107820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147113_ok]
  decide +kernel
def t107819 : CertTree := (.advance 0 2 t147112)
theorem t107819_ok : checkTreeNode 11 72 10 [6,4,0,1,7,9,0,0,3,2] [] [] t107819 = true := by
  dsimp only [t107819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147112_ok]
  decide +kernel
def t107818 : CertTree := (.conflictDup 0 2 2 4)
theorem t107818_ok : checkTreeNode 11 72 10 [6,4,9,1,7,0,0,0,3,2] [] [] t107818 = true := by
  decide +kernel
def t107817 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107817_ok : checkTreeNode 11 72 10 [6,4,0,1,7,0,0,0,3,2] [9] [] t107817 = true := by
  decide +kernel
def t68414 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t68414_ok : checkTreeNode 11 72 9 [0,4,0,1,0,7,8,6,3,2] [] [] t68414 = true := by
  decide +kernel
def t68413 : CertTree := (.conflictDup 3 5 7 9)
theorem t68413_ok : checkTreeNode 11 72 9 [0,4,0,1,8,7,0,6,3,2] [] [] t68413 = true := by
  decide +kernel
def t68412 : CertTree := (.conflictDup 2 4 7 9)
theorem t68412_ok : checkTreeNode 11 72 9 [0,4,8,1,0,7,0,6,3,2] [] [] t68412 = true := by
  decide +kernel
def t68411 : CertTree := (.advance 7 9 t107855)
theorem t68411_ok : checkTreeNode 11 72 9 [8,4,0,1,0,7,0,6,3,2] [] [] t68411 = true := by
  dsimp only [t68411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107855_ok]
  decide +kernel
def t68410 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68410_ok : checkTreeNode 11 72 9 [0,4,0,1,0,7,0,6,3,2] [8] [] t68410 = true := by
  decide +kernel
def t68409 : CertTree := (.conflictDup 0 2 7 9)
theorem t68409_ok : checkTreeNode 11 72 9 [7,4,0,1,0,0,6,8,3,2] [] [] t68409 = true := by
  decide +kernel
def t68408 : CertTree := (.branch false t107851 [(2,t107852),(4,t107853),(7,t107854)])
theorem t68408_ok : checkTreeNode 11 72 9 [7,4,0,1,0,8,6,0,3,2] [] [] t68408 = true := by
  dsimp only [t68408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107851_ok,t107852_ok,t107853_ok,t107854_ok]
  decide +kernel
def t68407 : CertTree := (.advance 3 5 t107850)
theorem t68407_ok : checkTreeNode 11 72 9 [7,4,0,1,8,0,6,0,3,2] [] [] t68407 = true := by
  dsimp only [t68407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107850_ok]
  decide +kernel
def t68406 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946),(1,p 0x318c)] [])
theorem t68406_ok : checkTreeNode 11 72 9 [7,4,8,1,0,0,6,0,3,2] [] [] t68406 = true := by
  decide +kernel
def t68405 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68405_ok : checkTreeNode 11 72 9 [7,4,0,1,0,0,6,0,3,2] [8] [] t68405 = true := by
  decide +kernel
def t68404 : CertTree := (.dual 10004 [(78,p 0x4c929068c310b),(310,p 0x3c62905883109),(930,p 0x3462905883109),(232,p 0xd18a4083185),(698,p 0x58a5205),(1861,p 0x3)] [])
theorem t68404_ok : checkTreeNode 11 72 9 [0,4,0,1,0,6,8,7,3,2] [] [] t68404 = true := by
  decide +kernel
def t68403 : CertTree := (.dual 10 [(1,p 0x5473985883105),(1,p 0x839c5883105),(3,p 0xe7385)] [])
theorem t68403_ok : checkTreeNode 11 72 9 [0,4,0,1,8,6,0,7,3,2] [] [] t68403 = true := by
  decide +kernel
def t68402 : CertTree := (.conflictDup 1 3 7 10)
theorem t68402_ok : checkTreeNode 11 72 9 [0,4,8,1,0,6,0,7,3,2] [] [] t68402 = true := by
  decide +kernel
def t68401 : CertTree := (.conflictDup 0 2 7 10)
theorem t68401_ok : checkTreeNode 11 72 9 [8,4,0,1,0,6,0,7,3,2] [] [] t68401 = true := by
  decide +kernel
def t68400 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t68400_ok : checkTreeNode 11 72 9 [0,4,0,1,0,6,0,7,3,2] [8] [] t68400 = true := by
  decide +kernel
def t68399 : CertTree := (.conflictDup 0 2 7 9)
theorem t68399_ok : checkTreeNode 11 72 9 [7,4,0,1,0,6,0,8,3,2] [] [] t68399 = true := by
  decide +kernel
def t68398 : CertTree := (.branch false t107846 [(2,t107847),(4,t107848),(7,t107849)])
theorem t68398_ok : checkTreeNode 11 72 9 [7,4,0,1,0,6,8,0,3,2] [] [] t68398 = true := by
  dsimp only [t68398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107846_ok,t107847_ok,t107848_ok,t107849_ok]
  decide +kernel
def t68397 : CertTree := (.advance 3 5 t107845)
theorem t68397_ok : checkTreeNode 11 72 9 [7,4,0,1,8,6,0,0,3,2] [] [] t68397 = true := by
  dsimp only [t68397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107845_ok]
  decide +kernel
def t68396 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t68396_ok : checkTreeNode 11 72 9 [7,4,8,1,0,6,0,0,3,2] [] [] t68396 = true := by
  decide +kernel
def t68395 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68395_ok : checkTreeNode 11 72 9 [7,4,0,1,0,6,0,0,3,2] [8] [] t68395 = true := by
  decide +kernel
def t68394 : CertTree := (.dual 10 [(1,p 0x2a78c62863105883105),(1,p 0x2268c62863105883105),(3,p 0x78c6305)] [])
theorem t68394_ok : checkTreeNode 11 72 9 [0,4,0,1,6,0,0,8,3,2] [] [] t68394 = true := by
  decide +kernel
def t68393 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t68393_ok : checkTreeNode 11 72 9 [0,4,0,1,6,0,8,0,3,2] [] [] t68393 = true := by
  decide +kernel
def t68392 : CertTree := (.dual 5001 [(326,p 0x55528e610728839068c310b),(109,p 0x55520e60e728739068a3109),(217,p 0x151ce7083185)] [])
theorem t68392_ok : checkTreeNode 11 72 9 [0,4,0,1,6,8,0,0,3,2] [] [] t68392 = true := by
  decide +kernel
def t68391 : CertTree := (.dual 30 [(1,p 0x2aaaa418a1cc40c618b),(2,p 0x155511cc50c6209),(2,p 0xa9e78c6287),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t68391_ok : checkTreeNode 11 72 9 [0,4,8,1,6,0,0,0,3,2] [] [] t68391 = true := by
  decide +kernel
def t68390 : CertTree := (.branch false t107840 [(2,t107841),(5,t107842),(6,t107843),(7,t107844)])
theorem t68390_ok : checkTreeNode 11 72 9 [8,4,0,1,6,0,0,0,3,2] [] [] t68390 = true := by
  dsimp only [t68390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107840_ok,t107841_ok,t107842_ok,t107843_ok,t107844_ok]
  decide +kernel
def t68389 : CertTree := (.dual 30 [(1,p 0xaaaa90628731068a310b),(2,p 0xaaa88e62863105883109),(2,p 0x54f3c63143863107),(1,p 0x78c6305),(9,p 0x3)] [])
theorem t68389_ok : checkTreeNode 11 72 9 [0,4,0,1,6,0,0,0,3,2] [8] [] t68389 = true := by
  decide +kernel
def t68388 : CertTree := (.branch false t107836 [(2,t107837),(4,t107838),(5,t107839)])
theorem t68388_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,7,8,3,2] [] [] t68388 = true := by
  dsimp only [t68388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107836_ok,t107837_ok,t107838_ok,t107839_ok]
  decide +kernel
def t68387 : CertTree := (.branch false t107832 [(2,t107833),(4,t107834),(7,t107835)])
theorem t68387_ok : checkTreeNode 11 72 9 [6,4,0,1,0,8,7,0,3,2] [] [] t68387 = true := by
  dsimp only [t68387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107832_ok,t107833_ok,t107834_ok,t107835_ok]
  decide +kernel
def t68386 : CertTree := (.advance 3 5 t107831)
theorem t68386_ok : checkTreeNode 11 72 9 [6,4,0,1,8,0,7,0,3,2] [] [] t68386 = true := by
  dsimp only [t68386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107831_ok]
  decide +kernel
def t68385 : CertTree := (.dual 5 [(1,p 0xa92838f3462902946),(1,p 0x318c)] [])
theorem t68385_ok : checkTreeNode 11 72 9 [6,4,8,1,0,0,7,0,3,2] [] [] t68385 = true := by
  decide +kernel
def t68384 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t68384_ok : checkTreeNode 11 72 9 [6,4,0,1,0,0,7,0,3,2] [8] [] t68384 = true := by
  decide +kernel
def t68383 : CertTree := (.branch false t107827 [(2,t107828),(4,t107829),(6,t107830)])
theorem t68383_ok : checkTreeNode 11 72 9 [6,4,0,1,0,7,0,8,3,2] [] [] t68383 = true := by
  dsimp only [t68383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107827_ok,t107828_ok,t107829_ok,t107830_ok]
  decide +kernel
def t68382 : CertTree := (.branch false t107823 [(2,t107824),(4,t107825),(7,t107826)])
theorem t68382_ok : checkTreeNode 11 72 9 [6,4,0,1,0,7,8,0,3,2] [] [] t68382 = true := by
  dsimp only [t68382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107823_ok,t107824_ok,t107825_ok,t107826_ok]
  decide +kernel
def t68381 : CertTree := (.advance 3 5 t107822)
theorem t68381_ok : checkTreeNode 11 72 9 [6,4,0,1,8,7,0,0,3,2] [] [] t68381 = true := by
  dsimp only [t68381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107822_ok]
  decide +kernel
def t68380 : CertTree := (.dual 5 [(1,p 0xaa239cc3462902946),(1,p 0x89e39cc)] [])
theorem t68380_ok : checkTreeNode 11 72 9 [6,4,8,1,0,7,0,0,3,2] [] [] t68380 = true := by
  decide +kernel
def t68379 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t68379_ok : checkTreeNode 11 72 9 [6,4,0,1,0,7,0,0,3,2] [8] [] t68379 = true := by
  decide +kernel
def t68378 : CertTree := (.branch false t107817 [(2,t107818),(5,t107819),(6,t107820),(7,t107821)])
theorem t68378_ok : checkTreeNode 11 72 9 [6,4,0,1,7,0,0,0,3,2] [] [] t68378 = true := by
  dsimp only [t68378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107817_ok,t107818_ok,t107819_ok,t107820_ok,t107821_ok]
  decide +kernel
def t36799 : CertTree := (.dual 2 [(1,p 0x3cb14a4083185)] [])
theorem t36799_ok : checkTreeNode 11 72 8 [0,4,0,1,0,0,7,6,3,2] [] [] t36799 = true := by
  decide +kernel
def t36798 : CertTree := (.branch false t68410 [(0,t68411),(2,t68412),(4,t68413),(6,t68414)])
theorem t36798_ok : checkTreeNode 11 72 8 [0,4,0,1,0,7,0,6,3,2] [] [] t36798 = true := by
  dsimp only [t36798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68410_ok,t68411_ok,t68412_ok,t68413_ok,t68414_ok]
  decide +kernel
def t36797 : CertTree := (.dual 10000 [(222,p 0x2aa90628731068a310b),(1556,p 0x2668c62863105883105),(2889,p 0x78c6305)] [])
theorem t36797_ok : checkTreeNode 11 72 8 [0,4,0,1,7,0,0,6,3,2] [] [] t36797 = true := by
  decide +kernel
def t36796 : CertTree := (.conflictDup 1 3 7 10)
theorem t36796_ok : checkTreeNode 11 72 8 [0,4,7,1,0,0,0,6,3,2] [] [] t36796 = true := by
  decide +kernel
def t36795 : CertTree := (.conflictDup 0 2 7 10)
theorem t36795_ok : checkTreeNode 11 72 8 [7,4,0,1,0,0,0,6,3,2] [] [] t36795 = true := by
  decide +kernel
def t36794 : CertTree := (.dual 30 [(1,p 0x55544729068a310b),(2,p 0x5513c62905883109),(2,p 0x3cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t36794_ok : checkTreeNode 11 72 8 [0,4,0,1,0,0,0,6,3,2] [7] [] t36794 = true := by
  decide +kernel
def t36793 : CertTree := (.dual 2 [(1,p 0x3cb14a4083185)] [])
theorem t36793_ok : checkTreeNode 11 72 8 [0,4,0,1,0,0,6,7,3,2] [] [] t36793 = true := by
  decide +kernel
def t36792 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c729068a3109)] [])
theorem t36792_ok : checkTreeNode 11 72 8 [0,4,0,1,0,7,6,0,3,2] [] [] t36792 = true := by
  decide +kernel
def t36791 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t36791_ok : checkTreeNode 11 72 8 [0,4,0,1,7,0,6,0,3,2] [] [] t36791 = true := by
  decide +kernel
def t36790 : CertTree := (.dual 9999 [(667,p 0x54a41c99e394814a30a5109),(666,p 0x2a520e44f1ca40a5189),(4667,p 0x3)] [])
theorem t36790_ok : checkTreeNode 11 72 8 [0,4,7,1,0,0,6,0,3,2] [] [] t36790 = true := by
  decide +kernel
def t36789 : CertTree := (.branch false t68405 [(2,t68406),(4,t68407),(5,t68408),(7,t68409)])
theorem t36789_ok : checkTreeNode 11 72 8 [7,4,0,1,0,0,6,0,3,2] [] [] t36789 = true := by
  dsimp only [t36789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68405_ok,t68406_ok,t68407_ok,t68408_ok,t68409_ok]
  decide +kernel
def t36788 : CertTree := (.dual 30 [(1,p 0xa94839544729068a310b),(2,p 0xa9483913c62905883109),(2,p 0x14840f3452903863107),(1,p 0x68a5285),(9,p 0x3)] [])
theorem t36788_ok : checkTreeNode 11 72 8 [0,4,0,1,0,0,6,0,3,2] [7] [] t36788 = true := by
  decide +kernel
def t36787 : CertTree := (.branch false t68400 [(0,t68401),(2,t68402),(4,t68403),(6,t68404)])
theorem t36787_ok : checkTreeNode 11 72 8 [0,4,0,1,0,6,0,7,3,2] [] [] t36787 = true := by
  dsimp only [t36787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68400_ok,t68401_ok,t68402_ok,t68403_ok,t68404_ok]
  decide +kernel
def t36786 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c729068a3109)] [])
theorem t36786_ok : checkTreeNode 11 72 8 [0,4,0,1,0,6,7,0,3,2] [] [] t36786 = true := by
  decide +kernel
def t36785 : CertTree := (.dual 10000 [(476,p 0x55528e614728a39078c310d),(953,p 0x153c73984883105),(5238,p 0x3)] [])
theorem t36785_ok : checkTreeNode 11 72 8 [0,4,0,1,7,6,0,0,3,2] [] [] t36785 = true := by
  decide +kernel
def t36784 : CertTree := (.dual 9999 [(833,p 0x55524e61e314818a30a5109),(417,p 0x2a990730d18a40c5189),(208,p 0x2a88e730d14a40a5189),(625,p 0xe7383),(3542,p 0x3)] [])
theorem t36784_ok : checkTreeNode 11 72 8 [0,4,7,1,0,6,0,0,3,2] [] [] t36784 = true := by
  decide +kernel
def t36783 : CertTree := (.branch false t68395 [(2,t68396),(4,t68397),(6,t68398),(7,t68399)])
theorem t36783_ok : checkTreeNode 11 72 8 [7,4,0,1,0,6,0,0,3,2] [] [] t36783 = true := by
  dsimp only [t36783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68395_ok,t68396_ok,t68397_ok,t68398_ok,t68399_ok]
  decide +kernel
def t36782 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t36782_ok : checkTreeNode 11 72 8 [0,4,0,1,0,6,0,0,3,2] [7] [] t36782 = true := by
  decide +kernel
def t36781 : CertTree := (.branch false t68389 [(0,t68390),(2,t68391),(5,t68392),(6,t68393),(7,t68394)])
theorem t36781_ok : checkTreeNode 11 72 8 [0,4,0,1,6,0,0,0,3,2] [] [] t36781 = true := by
  dsimp only [t36781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68389_ok,t68390_ok,t68391_ok,t68392_ok,t68393_ok,t68394_ok]
  decide +kernel
def t36780 : CertTree := (.conflictDup 0 2 7 9)
theorem t36780_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,0,7,3,2] [] [] t36780 = true := by
  decide +kernel
def t36779 : CertTree := (.branch false t68384 [(2,t68385),(4,t68386),(5,t68387),(7,t68388)])
theorem t36779_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,7,0,3,2] [] [] t36779 = true := by
  dsimp only [t36779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68384_ok,t68385_ok,t68386_ok,t68387_ok,t68388_ok]
  decide +kernel
def t36778 : CertTree := (.branch false t68379 [(2,t68380),(4,t68381),(6,t68382),(7,t68383)])
theorem t36778_ok : checkTreeNode 11 72 8 [6,4,0,1,0,7,0,0,3,2] [] [] t36778 = true := by
  dsimp only [t36778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68379_ok,t68380_ok,t68381_ok,t68382_ok,t68383_ok]
  decide +kernel
def t36777 : CertTree := (.advance 3 5 t68378)
theorem t36777_ok : checkTreeNode 11 72 8 [6,4,0,1,7,0,0,0,3,2] [] [] t36777 = true := by
  dsimp only [t36777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68378_ok]
  decide +kernel
def t36776 : CertTree := (.dual 2 [(1,p 0x99e7962948)] [])
theorem t36776_ok : checkTreeNode 11 72 8 [6,4,7,1,0,0,0,0,3,2] [] [] t36776 = true := by
  decide +kernel
def t36775 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t36775_ok : checkTreeNode 11 72 8 [6,4,0,1,0,0,0,0,3,2] [7] [] t36775 = true := by
  decide +kernel
def t17143 : CertTree := (.branch false t36794 [(0,t36795),(2,t36796),(4,t36797),(5,t36798),(6,t36799)])
theorem t17143_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,0,6,3,2] [] [] t17143 = true := by
  dsimp only [t17143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36794_ok,t36795_ok,t36796_ok,t36797_ok,t36798_ok,t36799_ok]
  decide +kernel
def t17142 : CertTree := (.branch false t36788 [(0,t36789),(2,t36790),(4,t36791),(5,t36792),(7,t36793)])
theorem t17142_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,6,0,3,2] [] [] t17142 = true := by
  dsimp only [t17142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36788_ok,t36789_ok,t36790_ok,t36791_ok,t36792_ok,t36793_ok]
  decide +kernel
def t17141 : CertTree := (.branch false t36782 [(0,t36783),(2,t36784),(4,t36785),(6,t36786),(7,t36787)])
theorem t17141_ok : checkTreeNode 11 72 7 [0,4,0,1,0,6,0,0,3,2] [] [] t17141 = true := by
  dsimp only [t17141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36782_ok,t36783_ok,t36784_ok,t36785_ok,t36786_ok,t36787_ok]
  decide +kernel
def t17140 : CertTree := (.advance 3 5 t36781)
theorem t17140_ok : checkTreeNode 11 72 7 [0,4,0,1,6,0,0,0,3,2] [] [] t17140 = true := by
  dsimp only [t17140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36781_ok]
  decide +kernel
def t17139 : CertTree := (.dual 9999 [(833,p 0xaaa99e314818a30a5109),(417,p 0x55344d18a40c5189),(208,p 0x5513cd14a40a5189),(209,p 0x78c6303),(416,p 0xe7383),(3542,p 0x3)] [])
theorem t17139_ok : checkTreeNode 11 72 7 [0,4,6,1,0,0,0,0,3,2] [] [] t17139 = true := by
  decide +kernel
def t17138 : CertTree := (.branch false t36775 [(2,t36776),(4,t36777),(5,t36778),(6,t36779),(7,t36780)])
theorem t17138_ok : checkTreeNode 11 72 7 [6,4,0,1,0,0,0,0,3,2] [] [] t17138 = true := by
  dsimp only [t17138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36775_ok,t36776_ok,t36777_ok,t36778_ok,t36779_ok,t36780_ok]
  decide +kernel
def t17137 : CertTree := (.dual 30 [(1,p 0x1555544729068a310b),(2,p 0x155513c62905883109),(2,p 0x153cf3452903863107),(1,p 0x1e68a5285),(9,p 0x3)] [])
theorem t17137_ok : checkTreeNode 11 72 7 [0,4,0,1,0,0,0,0,3,2] [6] [] t17137 = true := by
  decide +kernel
def t6059 : CertTree := (.branch false t17137 [(0,t17138),(2,t17139),(4,t17140),(5,t17141),(6,t17142),(7,t17143)])
theorem t6059_ok : checkTreeNode 11 72 6 [0,4,0,1,0,0,0,0,3,2] [] [] t6059 = true := by
  dsimp only [t6059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17137_ok,t17138_ok,t17139_ok,t17140_ok,t17141_ok,t17142_ok,t17143_ok]
  decide +kernel
def t1679 : CertTree := (.conflictDup 3 5 8 10)
theorem t1679_ok : checkTreeNode 11 72 5 [0,0,0,1,4,0,0,0,3,2] [] [] t1679 = true := by
  decide +kernel
def t1678 : CertTree := (.conflictDup 2 4 8 10)
theorem t1678_ok : checkTreeNode 11 72 5 [0,0,4,1,0,0,0,0,3,2] [] [] t1678 = true := by
  decide +kernel
def t1677 : CertTree := (.advance 8 10 t6059)
theorem t1677_ok : checkTreeNode 11 72 5 [0,4,0,1,0,0,0,0,3,2] [] [] t1677 = true := by
  dsimp only [t1677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6059_ok]
  decide +kernel
end Pure11L72
