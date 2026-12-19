import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230356 : CertTree := (.conflictDup 1 4 7 10)
theorem t230356_ok : checkTreeNode 11 72 19 [1,6,18,2,8,5,4,12,11,3] [] [] t230356 = true := by
  decide +kernel
def t230355 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230355_ok : checkTreeNode 11 72 19 [1,6,0,2,8,5,4,12,11,3] [18] [] t230355 = true := by
  decide +kernel
def t230354 : CertTree := (.conflictDup 0 4 7 10)
theorem t230354_ok : checkTreeNode 11 72 19 [1,10,14,2,5,8,4,18,6,3] [] [] t230354 = true := by
  decide +kernel
def t230353 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230353_ok : checkTreeNode 11 72 19 [1,10,14,2,5,8,4,0,6,3] [18] [] t230353 = true := by
  decide +kernel
def t229881 : CertTree := (.branch false t230355 [(2,t230356)])
theorem t229881_ok : checkTreeNode 11 72 18 [1,6,0,2,8,5,4,12,11,3] [] [] t229881 = true := by
  dsimp only [t229881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230355_ok,t230356_ok]
  decide +kernel
def t229880 : CertTree := (.branch false t230353 [(7,t230354)])
theorem t229880_ok : checkTreeNode 11 72 18 [1,10,14,2,5,8,4,0,6,3] [] [] t229880 = true := by
  dsimp only [t229880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230353_ok,t230354_ok]
  decide +kernel
def t228582 : CertTree := (.advance 4 7 t229881)
theorem t228582_ok : checkTreeNode 11 72 17 [1,6,0,2,8,5,4,12,11,3] [] [] t228582 = true := by
  dsimp only [t228582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229881_ok]
  decide +kernel
def t228581 : CertTree := (.conflictDup 4 6 6 10)
theorem t228581_ok : checkTreeNode 11 72 17 [1,10,13,2,5,16,4,8,6,3] [] [] t228581 = true := by
  decide +kernel
def t228580 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t228580_ok : checkTreeNode 11 72 17 [1,10,13,2,5,0,4,8,6,3] [16] [] t228580 = true := by
  decide +kernel
def t228579 : CertTree := (.conflictDup 2 5 7 10)
theorem t228579_ok : checkTreeNode 11 72 17 [1,10,16,2,5,8,4,14,6,3] [] [] t228579 = true := by
  decide +kernel
def t228578 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228578_ok : checkTreeNode 11 72 17 [1,10,0,2,5,8,4,14,6,3] [16] [] t228578 = true := by
  decide +kernel
def t228577 : CertTree := (.advance 4 7 t229880)
theorem t228577_ok : checkTreeNode 11 72 17 [1,10,14,2,5,8,4,0,6,3] [] [] t228577 = true := by
  dsimp only [t228577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229880_ok]
  decide +kernel
def t226030 : CertTree := (.conflictDup 2 4 6 9)
theorem t226030_ok : checkTreeNode 11 72 16 [1,6,15,2,10,14,4,5,8,3] [] [] t226030 = true := by
  decide +kernel
def t226029 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226029_ok : checkTreeNode 11 72 16 [1,6,0,2,10,14,4,5,8,3] [15] [] t226029 = true := by
  decide +kernel
def t226028 : CertTree := (.advance 6 8 t228582)
theorem t226028_ok : checkTreeNode 11 72 16 [1,6,0,2,8,5,4,12,11,3] [] [] t226028 = true := by
  dsimp only [t226028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228582_ok]
  decide +kernel
def t226027 : CertTree := (.branch false t228580 [(5,t228581)])
theorem t226027_ok : checkTreeNode 11 72 16 [1,10,13,2,5,0,4,8,6,3] [] [] t226027 = true := by
  dsimp only [t226027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228580_ok,t228581_ok]
  decide +kernel
def t226026 : CertTree := (.branch false t228578 [(2,t228579)])
theorem t226026_ok : checkTreeNode 11 72 16 [1,10,0,2,5,8,4,14,6,3] [] [] t226026 = true := by
  dsimp only [t226026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228578_ok,t228579_ok]
  decide +kernel
def t226025 : CertTree := (.advance 2 4 t228577)
theorem t226025_ok : checkTreeNode 11 72 16 [1,10,14,2,5,8,4,0,6,3] [] [] t226025 = true := by
  dsimp only [t226025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228577_ok]
  decide +kernel
def t220725 : CertTree := (.branch false t226029 [(2,t226030)])
theorem t220725_ok : checkTreeNode 11 72 15 [1,6,0,2,10,14,4,5,8,3] [] [] t220725 = true := by
  dsimp only [t220725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226029_ok,t226030_ok]
  decide +kernel
def t220724 : CertTree := (.conflictDup 2 4 7 10)
theorem t220724_ok : checkTreeNode 11 72 15 [1,6,14,2,10,0,4,5,8,3] [] [] t220724 = true := by
  decide +kernel
def t220723 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t220723_ok : checkTreeNode 11 72 15 [1,6,0,2,10,0,4,5,8,3] [14] [] t220723 = true := by
  decide +kernel
def t220722 : CertTree := (.advance 3 6 t226028)
theorem t220722_ok : checkTreeNode 11 72 15 [1,6,0,2,8,5,4,12,11,3] [] [] t220722 = true := by
  dsimp only [t220722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226028_ok]
  decide +kernel
def t220721 : CertTree := (.advance 2 4 t226027)
theorem t220721_ok : checkTreeNode 11 72 15 [1,10,13,2,5,0,4,8,6,3] [] [] t220721 = true := by
  dsimp only [t220721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226027_ok]
  decide +kernel
def t220720 : CertTree := (.advance 3 6 t226026)
theorem t220720_ok : checkTreeNode 11 72 15 [1,10,0,2,5,8,4,14,6,3] [] [] t220720 = true := by
  dsimp only [t220720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226026_ok]
  decide +kernel
def t220719 : CertTree := (.advance 3 6 t226025)
theorem t220719_ok : checkTreeNode 11 72 15 [1,10,14,2,5,8,4,0,6,3] [] [] t220719 = true := by
  dsimp only [t220719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226025_ok]
  decide +kernel
def t220718 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220718_ok : checkTreeNode 11 72 15 [1,10,0,2,5,8,4,0,6,3] [14] [] t220718 = true := by
  decide +kernel
def t208644 : CertTree := (.branch false t220723 [(2,t220724),(5,t220725)])
theorem t208644_ok : checkTreeNode 11 72 14 [1,6,0,2,10,0,4,5,8,3] [] [] t208644 = true := by
  dsimp only [t208644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220723_ok,t220724_ok,t220725_ok]
  decide +kernel
def t208643 : CertTree := (.conflictDup 0 4 7 9)
theorem t208643_ok : checkTreeNode 11 72 14 [1,11,6,2,0,5,4,13,7,3] [] [] t208643 = true := by
  decide +kernel
def t208642 : CertTree := (.conflictDup 0 3 4 6)
theorem t208642_ok : checkTreeNode 11 72 14 [1,11,6,2,13,5,4,0,7,3] [] [] t208642 = true := by
  decide +kernel
def t208641 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208641_ok : checkTreeNode 11 72 14 [1,11,6,2,0,5,4,0,7,3] [13] [] t208641 = true := by
  decide +kernel
def t208640 : CertTree := (.conflictDup 3 7 7 9)
theorem t208640_ok : checkTreeNode 11 72 14 [1,6,0,2,10,5,4,13,8,3] [] [] t208640 = true := by
  decide +kernel
def t208639 : CertTree := (.conflictDup 1 3 4 7)
theorem t208639_ok : checkTreeNode 11 72 14 [1,6,13,2,10,5,4,0,8,3] [] [] t208639 = true := by
  decide +kernel
def t208638 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t208638_ok : checkTreeNode 11 72 14 [1,6,0,2,10,5,4,0,8,3] [13] [] t208638 = true := by
  decide +kernel
def t208637 : CertTree := (.conflictDup 0 3 6 8)
theorem t208637_ok : checkTreeNode 11 72 14 [1,6,10,2,0,5,4,13,8,3] [] [] t208637 = true := by
  decide +kernel
def t208636 : CertTree := (.conflictDup 1 4 4 6)
theorem t208636_ok : checkTreeNode 11 72 14 [1,6,10,2,13,5,4,0,8,3] [] [] t208636 = true := by
  decide +kernel
def t208635 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t208635_ok : checkTreeNode 11 72 14 [1,6,10,2,0,5,4,0,8,3] [13] [] t208635 = true := by
  decide +kernel
def t208634 : CertTree := (.advance 8 10 t220722)
theorem t208634_ok : checkTreeNode 11 72 14 [1,6,0,2,8,5,4,12,11,3] [] [] t208634 = true := by
  dsimp only [t208634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220722_ok]
  decide +kernel
def t208633 : CertTree := (.conflictDup 5 7 7 10)
theorem t208633_ok : checkTreeNode 11 72 14 [1,10,0,2,5,13,4,8,6,3] [] [] t208633 = true := by
  decide +kernel
def t208632 : CertTree := (.advance 7 9 t220721)
theorem t208632_ok : checkTreeNode 11 72 14 [1,10,13,2,5,0,4,8,6,3] [] [] t208632 = true := by
  dsimp only [t208632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220721_ok]
  decide +kernel
def t208631 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t208631_ok : checkTreeNode 11 72 14 [1,10,0,2,5,0,4,8,6,3] [13] [] t208631 = true := by
  decide +kernel
def t208630 : CertTree := (.branch false t220718 [(2,t220719),(7,t220720)])
theorem t208630_ok : checkTreeNode 11 72 14 [1,10,0,2,5,8,4,0,6,3] [] [] t208630 = true := by
  dsimp only [t208630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220718_ok,t220719_ok,t220720_ok]
  decide +kernel
def t208629 : CertTree := (.conflictDup 1 4 6 8)
theorem t208629_ok : checkTreeNode 11 72 14 [1,10,5,2,0,8,4,13,6,3] [] [] t208629 = true := by
  decide +kernel
def t208628 : CertTree := (.conflictDup 1 3 3 5)
theorem t208628_ok : checkTreeNode 11 72 14 [1,10,5,2,13,8,4,0,6,3] [] [] t208628 = true := by
  decide +kernel
def t208627 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t208627_ok : checkTreeNode 11 72 14 [1,10,5,2,0,8,4,0,6,3] [13] [] t208627 = true := by
  decide +kernel
def t185754 : CertTree := (.conflictDup 5 8 8 10)
theorem t185754_ok : checkTreeNode 11 72 13 [1,7,11,2,0,6,4,5,12,3] [] [] t185754 = true := by
  decide +kernel
def t185753 : CertTree := (.conflictDup 1 3 4 6)
theorem t185753_ok : checkTreeNode 11 72 13 [1,7,11,2,12,6,4,5,0,3] [] [] t185753 = true := by
  decide +kernel
def t185752 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t185752_ok : checkTreeNode 11 72 13 [1,7,11,2,0,6,4,5,0,3] [12] [] t185752 = true := by
  decide +kernel
def t185751 : CertTree := (.conflictDup 3 5 5 7)
theorem t185751_ok : checkTreeNode 11 72 13 [1,6,0,2,12,10,4,5,8,3] [] [] t185751 = true := by
  decide +kernel
def t185750 : CertTree := (.conflictDup 1 4 6 10)
theorem t185750_ok : checkTreeNode 11 72 13 [1,6,12,2,0,10,4,5,8,3] [] [] t185750 = true := by
  decide +kernel
def t185749 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t185749_ok : checkTreeNode 11 72 13 [1,6,0,2,0,10,4,5,8,3] [12] [] t185749 = true := by
  decide +kernel
def t185748 : CertTree := (.advance 7 9 t208644)
theorem t185748_ok : checkTreeNode 11 72 13 [1,6,0,2,10,0,4,5,8,3] [] [] t185748 = true := by
  dsimp only [t185748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208644_ok]
  decide +kernel
def t185747 : CertTree := (.conflictDup 5 7 7 9)
theorem t185747_ok : checkTreeNode 11 72 13 [1,6,0,2,8,12,4,5,11,3] [] [] t185747 = true := by
  decide +kernel
def t185746 : CertTree := (.conflictDup 2 4 8 10)
theorem t185746_ok : checkTreeNode 11 72 13 [1,6,12,2,8,0,4,5,11,3] [] [] t185746 = true := by
  decide +kernel
def t185745 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185745_ok : checkTreeNode 11 72 13 [1,6,0,2,8,0,4,5,11,3] [12] [] t185745 = true := by
  decide +kernel
def t185744 : CertTree := (.conflictDup 5 7 8 10)
theorem t185744_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,4,5,12,3] [] [] t185744 = true := by
  decide +kernel
def t185743 : CertTree := (.conflictDup 1 4 5 8)
theorem t185743_ok : checkTreeNode 11 72 13 [1,6,12,2,8,11,4,5,0,3] [] [] t185743 = true := by
  decide +kernel
def t185742 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t185742_ok : checkTreeNode 11 72 13 [1,6,0,2,8,11,4,5,0,3] [12] [] t185742 = true := by
  decide +kernel
def t185741 : CertTree := (.conflictDup 5 8 8 10)
theorem t185741_ok : checkTreeNode 11 72 13 [1,7,11,2,0,5,4,6,12,3] [] [] t185741 = true := by
  decide +kernel
def t185740 : CertTree := (.conflictDup 0 4 4 7)
theorem t185740_ok : checkTreeNode 11 72 13 [1,7,11,2,12,5,4,6,0,3] [] [] t185740 = true := by
  decide +kernel
def t185739 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t185739_ok : checkTreeNode 11 72 13 [1,7,11,2,0,5,4,6,0,3] [12] [] t185739 = true := by
  decide +kernel
def t185738 : CertTree := (.conflictDup 4 7 7 10)
theorem t185738_ok : checkTreeNode 11 72 13 [1,0,6,2,12,5,4,11,7,3] [] [] t185738 = true := by
  decide +kernel
def t185737 : CertTree := (.conflictDup 0 4 7 10)
theorem t185737_ok : checkTreeNode 11 72 13 [1,12,6,2,0,5,4,11,7,3] [] [] t185737 = true := by
  decide +kernel
def t185736 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t185736_ok : checkTreeNode 11 72 13 [1,0,6,2,0,5,4,11,7,3] [12] [] t185736 = true := by
  decide +kernel
def t185735 : CertTree := (.branch false t208641 [(4,t208642),(7,t208643)])
theorem t185735_ok : checkTreeNode 11 72 13 [1,11,6,2,0,5,4,0,7,3] [] [] t185735 = true := by
  dsimp only [t185735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208641_ok,t208642_ok,t208643_ok]
  decide +kernel
def t185734 : CertTree := (.conflictDup 4 7 7 10)
theorem t185734_ok : checkTreeNode 11 72 13 [1,6,0,2,12,5,4,10,8,3] [] [] t185734 = true := by
  decide +kernel
def t185733 : CertTree := (.conflictDup 0 4 7 10)
theorem t185733_ok : checkTreeNode 11 72 13 [1,6,12,2,0,5,4,10,8,3] [] [] t185733 = true := by
  decide +kernel
def t185732 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t185732_ok : checkTreeNode 11 72 13 [1,6,0,2,0,5,4,10,8,3] [12] [] t185732 = true := by
  decide +kernel
def t185731 : CertTree := (.branch false t208638 [(2,t208639),(7,t208640)])
theorem t185731_ok : checkTreeNode 11 72 13 [1,6,0,2,10,5,4,0,8,3] [] [] t185731 = true := by
  dsimp only [t185731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208638_ok,t208639_ok,t208640_ok]
  decide +kernel
def t185730 : CertTree := (.branch false t208635 [(4,t208636),(7,t208637)])
theorem t185730_ok : checkTreeNode 11 72 13 [1,6,10,2,0,5,4,0,8,3] [] [] t185730 = true := by
  dsimp only [t185730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208635_ok,t208636_ok,t208637_ok]
  decide +kernel
def t185729 : CertTree := (.advance 4 6 t208634)
theorem t185729_ok : checkTreeNode 11 72 13 [1,6,0,2,8,5,4,12,11,3] [] [] t185729 = true := by
  dsimp only [t185729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208634_ok]
  decide +kernel
def t185728 : CertTree := (.conflictDup 2 4 8 10)
theorem t185728_ok : checkTreeNode 11 72 13 [1,6,12,2,8,5,4,0,11,3] [] [] t185728 = true := by
  decide +kernel
def t185727 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185727_ok : checkTreeNode 11 72 13 [1,6,0,2,8,5,4,0,11,3] [12] [] t185727 = true := by
  decide +kernel
def t185726 : CertTree := (.branch false t208631 [(2,t208632),(5,t208633)])
theorem t185726_ok : checkTreeNode 11 72 13 [1,10,0,2,5,0,4,8,6,3] [] [] t185726 = true := by
  dsimp only [t185726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208631_ok,t208632_ok,t208633_ok]
  decide +kernel
def t185725 : CertTree := (.advance 4 6 t208630)
theorem t185725_ok : checkTreeNode 11 72 13 [1,10,0,2,5,8,4,0,6,3] [] [] t185725 = true := by
  dsimp only [t185725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208630_ok]
  decide +kernel
def t185724 : CertTree := (.conflictDup 4 6 7 9)
theorem t185724_ok : checkTreeNode 11 72 13 [1,8,0,2,5,12,4,6,11,3] [] [] t185724 = true := by
  decide +kernel
def t185723 : CertTree := (.conflictDup 2 4 8 10)
theorem t185723_ok : checkTreeNode 11 72 13 [1,8,12,2,5,0,4,6,11,3] [] [] t185723 = true := by
  decide +kernel
def t185722 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185722_ok : checkTreeNode 11 72 13 [1,8,0,2,5,0,4,6,11,3] [12] [] t185722 = true := by
  decide +kernel
def t185721 : CertTree := (.branch false t208627 [(4,t208628),(7,t208629)])
theorem t185721_ok : checkTreeNode 11 72 13 [1,10,5,2,0,8,4,0,6,3] [] [] t185721 = true := by
  dsimp only [t185721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208627_ok,t208628_ok,t208629_ok]
  decide +kernel
def t154187 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t154187_ok : checkTreeNode 11 72 12 [1,7,0,2,0,6,4,5,11,3] [] [] t154187 = true := by
  decide +kernel
def t154186 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t154186_ok : checkTreeNode 11 72 12 [1,7,0,2,11,6,4,5,0,3] [] [] t154186 = true := by
  decide +kernel
def t154185 : CertTree := (.branch false t185752 [(4,t185753),(8,t185754)])
theorem t154185_ok : checkTreeNode 11 72 12 [1,7,11,2,0,6,4,5,0,3] [] [] t154185 = true := by
  dsimp only [t154185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185752_ok,t185753_ok,t185754_ok]
  decide +kernel
def t154184 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t154184_ok : checkTreeNode 11 72 12 [1,7,0,2,0,6,4,5,0,3] [11] [] t154184 = true := by
  decide +kernel
def t154183 : CertTree := (.conflictDup 5 7 7 10)
theorem t154183_ok : checkTreeNode 11 72 12 [1,0,0,2,6,11,4,5,7,3] [] [] t154183 = true := by
  decide +kernel
def t154182 : CertTree := (.conflictDup 2 5 6 10)
theorem t154182_ok : checkTreeNode 11 72 12 [1,0,11,2,6,0,4,5,7,3] [] [] t154182 = true := by
  decide +kernel
def t154181 : CertTree := (.conflictDup 0 2 7 9)
theorem t154181_ok : checkTreeNode 11 72 12 [1,11,0,2,6,0,4,5,7,3] [] [] t154181 = true := by
  decide +kernel
def t154180 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t154180_ok : checkTreeNode 11 72 12 [1,0,0,2,6,0,4,5,7,3] [11] [] t154180 = true := by
  decide +kernel
def t154179 : CertTree := (.branch false t185749 [(2,t185750),(4,t185751)])
theorem t154179_ok : checkTreeNode 11 72 12 [1,6,0,2,0,10,4,5,8,3] [] [] t154179 = true := by
  dsimp only [t154179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185749_ok,t185750_ok,t185751_ok]
  decide +kernel
def t154178 : CertTree := (.advance 3 5 t185748)
theorem t154178_ok : checkTreeNode 11 72 12 [1,6,0,2,10,0,4,5,8,3] [] [] t154178 = true := by
  dsimp only [t154178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185748_ok]
  decide +kernel
def t154177 : CertTree := (.conflictDup 3 5 8 10)
theorem t154177_ok : checkTreeNode 11 72 12 [1,6,0,2,11,8,4,5,10,3] [] [] t154177 = true := by
  decide +kernel
def t154176 : CertTree := (.conflictDup 2 4 8 10)
theorem t154176_ok : checkTreeNode 11 72 12 [1,6,11,2,0,8,4,5,10,3] [] [] t154176 = true := by
  decide +kernel
def t154175 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t154175_ok : checkTreeNode 11 72 12 [1,6,0,2,0,8,4,5,10,3] [11] [] t154175 = true := by
  decide +kernel
def t154174 : CertTree := (.branch false t185745 [(2,t185746),(5,t185747)])
theorem t154174_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,4,5,11,3] [] [] t154174 = true := by
  dsimp only [t154174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185745_ok,t185746_ok,t185747_ok]
  decide +kernel
def t154173 : CertTree := (.branch false t185742 [(2,t185743),(8,t185744)])
theorem t154173_ok : checkTreeNode 11 72 12 [1,6,0,2,8,11,4,5,0,3] [] [] t154173 = true := by
  dsimp only [t154173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185742_ok,t185743_ok,t185744_ok]
  decide +kernel
def t154172 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t154172_ok : checkTreeNode 11 72 12 [1,6,11,2,8,0,4,5,0,3] [] [] t154172 = true := by
  decide +kernel
def t154171 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t154171_ok : checkTreeNode 11 72 12 [1,6,0,2,8,0,4,5,0,3] [11] [] t154171 = true := by
  decide +kernel
def t154170 : CertTree := (.conflictDup 1 3 8 10)
theorem t154170_ok : checkTreeNode 11 72 12 [1,6,8,2,0,0,4,5,11,3] [] [] t154170 = true := by
  decide +kernel
def t154169 : CertTree := (.conflictDup 0 3 5 7)
theorem t154169_ok : checkTreeNode 11 72 12 [1,6,8,2,0,11,4,5,0,3] [] [] t154169 = true := by
  decide +kernel
def t154168 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t154168_ok : checkTreeNode 11 72 12 [1,6,8,2,11,0,4,5,0,3] [] [] t154168 = true := by
  decide +kernel
def t154167 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t154167_ok : checkTreeNode 11 72 12 [1,6,8,2,0,0,4,5,0,3] [11] [] t154167 = true := by
  decide +kernel
def t154166 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t154166_ok : checkTreeNode 11 72 12 [1,7,0,2,0,5,4,6,11,3] [] [] t154166 = true := by
  decide +kernel
def t154165 : CertTree := (.dual 10002 [(1333,p 0x54a4a0524e2c418820c2),(334,p 0x2a525029270e18c4)] [])
theorem t154165_ok : checkTreeNode 11 72 12 [1,7,0,2,11,5,4,6,0,3] [] [] t154165 = true := by
  decide +kernel
def t154164 : CertTree := (.branch false t185739 [(4,t185740),(8,t185741)])
theorem t154164_ok : checkTreeNode 11 72 12 [1,7,11,2,0,5,4,6,0,3] [] [] t154164 = true := by
  dsimp only [t154164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185739_ok,t185740_ok,t185741_ok]
  decide +kernel
def t154163 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t154163_ok : checkTreeNode 11 72 12 [1,7,0,2,0,5,4,6,0,3] [11] [] t154163 = true := by
  decide +kernel
def t154162 : CertTree := (.branch false t185736 [(1,t185737),(4,t185738)])
theorem t154162_ok : checkTreeNode 11 72 12 [1,0,6,2,0,5,4,11,7,3] [] [] t154162 = true := by
  dsimp only [t154162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185736_ok,t185737_ok,t185738_ok]
  decide +kernel
def t154161 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t154161_ok : checkTreeNode 11 72 12 [1,0,6,2,11,5,4,0,7,3] [] [] t154161 = true := by
  decide +kernel
def t154160 : CertTree := (.advance 0 2 t185735)
theorem t154160_ok : checkTreeNode 11 72 12 [1,11,6,2,0,5,4,0,7,3] [] [] t154160 = true := by
  dsimp only [t154160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185735_ok]
  decide +kernel
def t154159 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154159_ok : checkTreeNode 11 72 12 [1,0,6,2,0,5,4,0,7,3] [11] [] t154159 = true := by
  decide +kernel
def t154158 : CertTree := (.branch false t185732 [(2,t185733),(4,t185734)])
theorem t154158_ok : checkTreeNode 11 72 12 [1,6,0,2,0,5,4,10,8,3] [] [] t154158 = true := by
  dsimp only [t154158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185732_ok,t185733_ok,t185734_ok]
  decide +kernel
def t154157 : CertTree := (.advance 3 5 t185731)
theorem t154157_ok : checkTreeNode 11 72 12 [1,6,0,2,10,5,4,0,8,3] [] [] t154157 = true := by
  dsimp only [t154157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185731_ok]
  decide +kernel
def t154156 : CertTree := (.advance 2 4 t185730)
theorem t154156_ok : checkTreeNode 11 72 12 [1,6,10,2,0,5,4,0,8,3] [] [] t154156 = true := by
  dsimp only [t154156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185730_ok]
  decide +kernel
def t154155 : CertTree := (.conflictDup 3 5 8 10)
theorem t154155_ok : checkTreeNode 11 72 12 [1,6,0,2,11,5,4,8,10,3] [] [] t154155 = true := by
  decide +kernel
def t154154 : CertTree := (.conflictDup 2 4 8 10)
theorem t154154_ok : checkTreeNode 11 72 12 [1,6,11,2,0,5,4,8,10,3] [] [] t154154 = true := by
  decide +kernel
def t154153 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t154153_ok : checkTreeNode 11 72 12 [1,6,0,2,0,5,4,8,10,3] [11] [] t154153 = true := by
  decide +kernel
def t154152 : CertTree := (.branch false t185727 [(2,t185728),(7,t185729)])
theorem t154152_ok : checkTreeNode 11 72 12 [1,6,0,2,8,5,4,0,11,3] [] [] t154152 = true := by
  dsimp only [t154152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185727_ok,t185728_ok,t185729_ok]
  decide +kernel
def t154151 : CertTree := (.conflictDup 3 6 6 8)
theorem t154151_ok : checkTreeNode 11 72 12 [1,6,0,2,8,5,4,11,0,3] [] [] t154151 = true := by
  decide +kernel
def t154150 : CertTree := (.conflictDup 1 3 4 7)
theorem t154150_ok : checkTreeNode 11 72 12 [1,6,11,2,8,5,4,0,0,3] [] [] t154150 = true := by
  decide +kernel
def t154149 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t154149_ok : checkTreeNode 11 72 12 [1,6,0,2,8,5,4,0,0,3] [11] [] t154149 = true := by
  decide +kernel
def t154148 : CertTree := (.conflictDup 1 3 8 10)
theorem t154148_ok : checkTreeNode 11 72 12 [1,6,8,2,0,5,4,0,11,3] [] [] t154148 = true := by
  decide +kernel
def t154147 : CertTree := (.conflictDup 0 3 6 8)
theorem t154147_ok : checkTreeNode 11 72 12 [1,6,8,2,0,5,4,11,0,3] [] [] t154147 = true := by
  decide +kernel
def t154146 : CertTree := (.conflictDup 1 4 4 6)
theorem t154146_ok : checkTreeNode 11 72 12 [1,6,8,2,11,5,4,0,0,3] [] [] t154146 = true := by
  decide +kernel
def t154145 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t154145_ok : checkTreeNode 11 72 12 [1,6,8,2,0,5,4,0,0,3] [11] [] t154145 = true := by
  decide +kernel
def t154144 : CertTree := (.advance 6 8 t185726)
theorem t154144_ok : checkTreeNode 11 72 12 [1,10,0,2,5,0,4,8,6,3] [] [] t154144 = true := by
  dsimp only [t154144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185726_ok]
  decide +kernel
def t154143 : CertTree := (.advance 5 7 t185725)
theorem t154143_ok : checkTreeNode 11 72 12 [1,10,0,2,5,8,4,0,6,3] [] [] t154143 = true := by
  dsimp only [t154143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185725_ok]
  decide +kernel
def t154142 : CertTree := (.conflictDup 2 5 6 8)
theorem t154142_ok : checkTreeNode 11 72 12 [1,0,8,2,5,0,4,11,6,3] [] [] t154142 = true := by
  decide +kernel
def t154141 : CertTree := (.conflictDup 2 5 5 7)
theorem t154141_ok : checkTreeNode 11 72 12 [1,0,8,2,5,11,4,0,6,3] [] [] t154141 = true := by
  decide +kernel
def t154140 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154140_ok : checkTreeNode 11 72 12 [1,11,8,2,5,0,4,0,6,3] [] [] t154140 = true := by
  decide +kernel
def t154139 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t154139_ok : checkTreeNode 11 72 12 [1,0,8,2,5,0,4,0,6,3] [11] [] t154139 = true := by
  decide +kernel
def t154138 : CertTree := (.branch false t185722 [(2,t185723),(5,t185724)])
theorem t154138_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,4,6,11,3] [] [] t154138 = true := by
  dsimp only [t154138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185722_ok,t185723_ok,t185724_ok]
  decide +kernel
def t154137 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2),(3,p 0x4a52)] [])
theorem t154137_ok : checkTreeNode 11 72 12 [1,8,0,2,5,11,4,6,0,3] [] [] t154137 = true := by
  decide +kernel
def t154136 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t154136_ok : checkTreeNode 11 72 12 [1,8,11,2,5,0,4,6,0,3] [] [] t154136 = true := by
  decide +kernel
def t154135 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t154135_ok : checkTreeNode 11 72 12 [1,8,0,2,5,0,4,6,0,3] [11] [] t154135 = true := by
  decide +kernel
def t154134 : CertTree := (.conflictDup 4 6 7 10)
theorem t154134_ok : checkTreeNode 11 72 12 [1,0,5,2,11,8,4,10,6,3] [] [] t154134 = true := by
  decide +kernel
def t154133 : CertTree := (.conflictDup 0 4 7 10)
theorem t154133_ok : checkTreeNode 11 72 12 [1,11,5,2,0,8,4,10,6,3] [] [] t154133 = true := by
  decide +kernel
def t154132 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t154132_ok : checkTreeNode 11 72 12 [1,0,5,2,0,8,4,10,6,3] [11] [] t154132 = true := by
  decide +kernel
def t154131 : CertTree := (.advance 5 7 t185721)
theorem t154131_ok : checkTreeNode 11 72 12 [1,10,5,2,0,8,4,0,6,3] [] [] t154131 = true := by
  dsimp only [t154131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185721_ok]
  decide +kernel
def t154130 : CertTree := (.conflictDup 2 5 6 8)
theorem t154130_ok : checkTreeNode 11 72 12 [1,0,5,2,8,0,4,11,6,3] [] [] t154130 = true := by
  decide +kernel
def t154129 : CertTree := (.conflictDup 2 5 5 7)
theorem t154129_ok : checkTreeNode 11 72 12 [1,0,5,2,8,11,4,0,6,3] [] [] t154129 = true := by
  decide +kernel
def t154128 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154128_ok : checkTreeNode 11 72 12 [1,11,5,2,8,0,4,0,6,3] [] [] t154128 = true := by
  decide +kernel
def t154127 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t154127_ok : checkTreeNode 11 72 12 [1,0,5,2,8,0,4,0,6,3] [11] [] t154127 = true := by
  decide +kernel
def t116498 : CertTree := (.branch false t154184 [(2,t154185),(4,t154186),(8,t154187)])
theorem t116498_ok : checkTreeNode 11 72 11 [1,7,0,2,0,6,4,5,0,3] [] [] t116498 = true := by
  dsimp only [t116498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154184_ok,t154185_ok,t154186_ok,t154187_ok]
  decide +kernel
def t116497 : CertTree := (.branch false t154180 [(1,t154181),(2,t154182),(5,t154183)])
theorem t116497_ok : checkTreeNode 11 72 11 [1,0,0,2,6,0,4,5,7,3] [] [] t116497 = true := by
  dsimp only [t116497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154180_ok,t154181_ok,t154182_ok,t154183_ok]
  decide +kernel
def t116496 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t116496_ok : checkTreeNode 11 72 11 [1,0,6,2,0,7,4,5,10,3] [] [] t116496 = true := by
  decide +kernel
def t116495 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t116495_ok : checkTreeNode 11 72 11 [1,0,6,2,10,7,4,5,0,3] [] [] t116495 = true := by
  decide +kernel
def t116494 : CertTree := (.conflictDup 1 3 5 8)
theorem t116494_ok : checkTreeNode 11 72 11 [1,10,6,2,0,7,4,5,0,3] [] [] t116494 = true := by
  decide +kernel
def t116493 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t116493_ok : checkTreeNode 11 72 11 [1,0,6,2,0,7,4,5,0,3] [10] [] t116493 = true := by
  decide +kernel
def t116492 : CertTree := (.advance 8 10 t154179)
theorem t116492_ok : checkTreeNode 11 72 11 [1,6,0,2,0,10,4,5,8,3] [] [] t116492 = true := by
  dsimp only [t116492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154179_ok]
  decide +kernel
def t116491 : CertTree := (.advance 8 10 t154178)
theorem t116491_ok : checkTreeNode 11 72 11 [1,6,0,2,10,0,4,5,8,3] [] [] t116491 = true := by
  dsimp only [t116491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154178_ok]
  decide +kernel
def t116490 : CertTree := (.conflictDup 1 3 7 10)
theorem t116490_ok : checkTreeNode 11 72 11 [1,6,10,2,0,0,4,5,8,3] [] [] t116490 = true := by
  decide +kernel
def t116489 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t116489_ok : checkTreeNode 11 72 11 [1,6,0,2,0,0,4,5,8,3] [10] [] t116489 = true := by
  decide +kernel
def t116488 : CertTree := (.branch false t154175 [(2,t154176),(4,t154177)])
theorem t116488_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,4,5,10,3] [] [] t116488 = true := by
  dsimp only [t116488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154175_ok,t154176_ok,t154177_ok]
  decide +kernel
def t116487 : CertTree := (.conflictDup 3 5 5 7)
theorem t116487_ok : checkTreeNode 11 72 11 [1,6,0,2,10,8,4,5,0,3] [] [] t116487 = true := by
  decide +kernel
def t116486 : CertTree := (.conflictDup 0 3 5 8)
theorem t116486_ok : checkTreeNode 11 72 11 [1,6,10,2,0,8,4,5,0,3] [] [] t116486 = true := by
  decide +kernel
def t116485 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t116485_ok : checkTreeNode 11 72 11 [1,6,0,2,0,8,4,5,0,3] [10] [] t116485 = true := by
  decide +kernel
def t116484 : CertTree := (.branch false t154171 [(2,t154172),(5,t154173),(8,t154174)])
theorem t116484_ok : checkTreeNode 11 72 11 [1,6,0,2,8,0,4,5,0,3] [] [] t116484 = true := by
  dsimp only [t116484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154171_ok,t154172_ok,t154173_ok,t154174_ok]
  decide +kernel
def t116483 : CertTree := (.branch false t154167 [(4,t154168),(5,t154169),(8,t154170)])
theorem t116483_ok : checkTreeNode 11 72 11 [1,6,8,2,0,0,4,5,0,3] [] [] t116483 = true := by
  dsimp only [t116483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154167_ok,t154168_ok,t154169_ok,t154170_ok]
  decide +kernel
def t116482 : CertTree := (.branch false t154163 [(2,t154164),(4,t154165),(8,t154166)])
theorem t116482_ok : checkTreeNode 11 72 11 [1,7,0,2,0,5,4,6,0,3] [] [] t116482 = true := by
  dsimp only [t116482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154163_ok,t154164_ok,t154165_ok,t154166_ok]
  decide +kernel
def t116481 : CertTree := (.branch false t154159 [(1,t154160),(4,t154161),(7,t154162)])
theorem t116481_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,4,0,7,3] [] [] t116481 = true := by
  dsimp only [t116481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154159_ok,t154160_ok,t154161_ok,t154162_ok]
  decide +kernel
def t116480 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t116480_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,4,7,10,3] [] [] t116480 = true := by
  decide +kernel
def t116479 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t116479_ok : checkTreeNode 11 72 11 [1,0,6,2,10,5,4,7,0,3] [] [] t116479 = true := by
  decide +kernel
def t116478 : CertTree := (.conflictDup 0 2 6 8)
theorem t116478_ok : checkTreeNode 11 72 11 [1,10,6,2,0,5,4,7,0,3] [] [] t116478 = true := by
  decide +kernel
def t116477 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t116477_ok : checkTreeNode 11 72 11 [1,0,6,2,0,5,4,7,0,3] [10] [] t116477 = true := by
  decide +kernel
def t116476 : CertTree := (.advance 8 10 t154158)
theorem t116476_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,4,10,8,3] [] [] t116476 = true := by
  dsimp only [t116476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154158_ok]
  decide +kernel
def t116475 : CertTree := (.advance 8 10 t154157)
theorem t116475_ok : checkTreeNode 11 72 11 [1,6,0,2,10,5,4,0,8,3] [] [] t116475 = true := by
  dsimp only [t116475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154157_ok]
  decide +kernel
def t116474 : CertTree := (.advance 8 10 t154156)
theorem t116474_ok : checkTreeNode 11 72 11 [1,6,10,2,0,5,4,0,8,3] [] [] t116474 = true := by
  dsimp only [t116474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154156_ok]
  decide +kernel
def t116473 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t116473_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,4,0,8,3] [10] [] t116473 = true := by
  decide +kernel
def t116472 : CertTree := (.branch false t154153 [(2,t154154),(4,t154155)])
theorem t116472_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,4,8,10,3] [] [] t116472 = true := by
  dsimp only [t116472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154153_ok,t154154_ok,t154155_ok]
  decide +kernel
def t116471 : CertTree := (.conflictDup 3 5 6 8)
theorem t116471_ok : checkTreeNode 11 72 11 [1,6,0,2,10,5,4,8,0,3] [] [] t116471 = true := by
  decide +kernel
def t116470 : CertTree := (.conflictDup 2 4 6 8)
theorem t116470_ok : checkTreeNode 11 72 11 [1,6,10,2,0,5,4,8,0,3] [] [] t116470 = true := by
  decide +kernel
def t116469 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t116469_ok : checkTreeNode 11 72 11 [1,6,0,2,0,5,4,8,0,3] [10] [] t116469 = true := by
  decide +kernel
def t116468 : CertTree := (.branch false t154149 [(2,t154150),(7,t154151),(8,t154152)])
theorem t116468_ok : checkTreeNode 11 72 11 [1,6,0,2,8,5,4,0,0,3] [] [] t116468 = true := by
  dsimp only [t116468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154149_ok,t154150_ok,t154151_ok,t154152_ok]
  decide +kernel
def t116467 : CertTree := (.branch false t154145 [(4,t154146),(7,t154147),(8,t154148)])
theorem t116467_ok : checkTreeNode 11 72 11 [1,6,8,2,0,5,4,0,0,3] [] [] t116467 = true := by
  dsimp only [t116467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154145_ok,t154146_ok,t154147_ok,t154148_ok]
  decide +kernel
def t116466 : CertTree := (.conflictDup 3 6 7 10)
theorem t116466_ok : checkTreeNode 11 72 11 [1,0,0,2,5,10,4,8,6,3] [] [] t116466 = true := by
  decide +kernel
def t116465 : CertTree := (.conflictDup 2 5 7 10)
theorem t116465_ok : checkTreeNode 11 72 11 [1,0,10,2,5,0,4,8,6,3] [] [] t116465 = true := by
  decide +kernel
def t116464 : CertTree := (.advance 0 2 t154144)
theorem t116464_ok : checkTreeNode 11 72 11 [1,10,0,2,5,0,4,8,6,3] [] [] t116464 = true := by
  dsimp only [t116464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154144_ok]
  decide +kernel
def t116463 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t116463_ok : checkTreeNode 11 72 11 [1,0,0,2,5,0,4,8,6,3] [10] [] t116463 = true := by
  decide +kernel
def t116462 : CertTree := (.conflictDup 3 7 7 10)
theorem t116462_ok : checkTreeNode 11 72 11 [1,0,0,2,5,8,4,10,6,3] [] [] t116462 = true := by
  decide +kernel
def t116461 : CertTree := (.conflictDup 2 4 5 7)
theorem t116461_ok : checkTreeNode 11 72 11 [1,0,10,2,5,8,4,0,6,3] [] [] t116461 = true := by
  decide +kernel
def t116460 : CertTree := (.advance 0 2 t154143)
theorem t116460_ok : checkTreeNode 11 72 11 [1,10,0,2,5,8,4,0,6,3] [] [] t116460 = true := by
  dsimp only [t116460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154143_ok]
  decide +kernel
def t116459 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t116459_ok : checkTreeNode 11 72 11 [1,0,0,2,5,8,4,0,6,3] [10] [] t116459 = true := by
  decide +kernel
def t116458 : CertTree := (.branch false t154139 [(1,t154140),(5,t154141),(7,t154142)])
theorem t116458_ok : checkTreeNode 11 72 11 [1,0,8,2,5,0,4,0,6,3] [] [] t116458 = true := by
  dsimp only [t116458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154139_ok,t154140_ok,t154141_ok,t154142_ok]
  decide +kernel
def t116457 : CertTree := (.branch false t154135 [(2,t154136),(5,t154137),(8,t154138)])
theorem t116457_ok : checkTreeNode 11 72 11 [1,8,0,2,5,0,4,6,0,3] [] [] t116457 = true := by
  dsimp only [t116457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154135_ok,t154136_ok,t154137_ok,t154138_ok]
  decide +kernel
def t116456 : CertTree := (.conflictDup 5 7 7 9)
theorem t116456_ok : checkTreeNode 11 72 11 [1,0,5,2,0,10,4,8,6,3] [] [] t116456 = true := by
  decide +kernel
def t116455 : CertTree := (.conflictDup 2 5 7 10)
theorem t116455_ok : checkTreeNode 11 72 11 [1,0,5,2,10,0,4,8,6,3] [] [] t116455 = true := by
  decide +kernel
def t116454 : CertTree := (.conflictDup 1 4 7 10)
theorem t116454_ok : checkTreeNode 11 72 11 [1,10,5,2,0,0,4,8,6,3] [] [] t116454 = true := by
  decide +kernel
def t116453 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t116453_ok : checkTreeNode 11 72 11 [1,0,5,2,0,0,4,8,6,3] [10] [] t116453 = true := by
  decide +kernel
def t116452 : CertTree := (.branch false t154132 [(1,t154133),(4,t154134)])
theorem t116452_ok : checkTreeNode 11 72 11 [1,0,5,2,0,8,4,10,6,3] [] [] t116452 = true := by
  dsimp only [t116452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154132_ok,t154133_ok,t154134_ok]
  decide +kernel
def t116451 : CertTree := (.conflictDup 3 5 5 7)
theorem t116451_ok : checkTreeNode 11 72 11 [1,0,5,2,10,8,4,0,6,3] [] [] t116451 = true := by
  decide +kernel
def t116450 : CertTree := (.advance 0 2 t154131)
theorem t116450_ok : checkTreeNode 11 72 11 [1,10,5,2,0,8,4,0,6,3] [] [] t116450 = true := by
  dsimp only [t116450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154131_ok]
  decide +kernel
def t116449 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t116449_ok : checkTreeNode 11 72 11 [1,0,5,2,0,8,4,0,6,3] [10] [] t116449 = true := by
  decide +kernel
def t116448 : CertTree := (.branch false t154127 [(1,t154128),(5,t154129),(7,t154130)])
theorem t116448_ok : checkTreeNode 11 72 11 [1,0,5,2,8,0,4,0,6,3] [] [] t116448 = true := by
  dsimp only [t116448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154127_ok,t154128_ok,t154129_ok,t154130_ok]
  decide +kernel
def t78005 : CertTree := (.advance 5 7 t116498)
theorem t78005_ok : checkTreeNode 11 72 10 [1,7,0,2,0,6,4,5,0,3] [] [] t78005 = true := by
  dsimp only [t78005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116498_ok]
  decide +kernel
def t78004 : CertTree := (.advance 8 10 t116497)
theorem t78004_ok : checkTreeNode 11 72 10 [1,0,0,2,6,0,4,5,7,3] [] [] t78004 = true := by
  dsimp only [t78004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116497_ok]
  decide +kernel
def t78003 : CertTree := (.branch false t116493 [(1,t116494),(4,t116495),(8,t116496)])
theorem t78003_ok : checkTreeNode 11 72 10 [1,0,6,2,0,7,4,5,0,3] [] [] t78003 = true := by
  dsimp only [t78003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116493_ok,t116494_ok,t116495_ok,t116496_ok]
  decide +kernel
def t78002 : CertTree := (.branch false t116489 [(2,t116490),(4,t116491),(5,t116492)])
theorem t78002_ok : checkTreeNode 11 72 10 [1,6,0,2,0,0,4,5,8,3] [] [] t78002 = true := by
  dsimp only [t78002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116489_ok,t116490_ok,t116491_ok,t116492_ok]
  decide +kernel
def t78001 : CertTree := (.branch false t116485 [(2,t116486),(4,t116487),(8,t116488)])
theorem t78001_ok : checkTreeNode 11 72 10 [1,6,0,2,0,8,4,5,0,3] [] [] t78001 = true := by
  dsimp only [t78001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116485_ok,t116486_ok,t116487_ok,t116488_ok]
  decide +kernel
def t78000 : CertTree := (.advance 3 5 t116484)
theorem t78000_ok : checkTreeNode 11 72 10 [1,6,0,2,8,0,4,5,0,3] [] [] t78000 = true := by
  dsimp only [t78000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116484_ok]
  decide +kernel
def t77999 : CertTree := (.advance 2 4 t116483)
theorem t77999_ok : checkTreeNode 11 72 10 [1,6,8,2,0,0,4,5,0,3] [] [] t77999 = true := by
  dsimp only [t77999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116483_ok]
  decide +kernel
def t77998 : CertTree := (.advance 6 8 t116482)
theorem t77998_ok : checkTreeNode 11 72 10 [1,7,0,2,0,5,4,6,0,3] [] [] t77998 = true := by
  dsimp only [t77998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116482_ok]
  decide +kernel
def t77997 : CertTree := (.advance 8 10 t116481)
theorem t77997_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,4,0,7,3] [] [] t77997 = true := by
  dsimp only [t77997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116481_ok]
  decide +kernel
def t77996 : CertTree := (.branch false t116477 [(1,t116478),(4,t116479),(8,t116480)])
theorem t77996_ok : checkTreeNode 11 72 10 [1,0,6,2,0,5,4,7,0,3] [] [] t77996 = true := by
  dsimp only [t77996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116477_ok,t116478_ok,t116479_ok,t116480_ok]
  decide +kernel
def t77995 : CertTree := (.branch false t116473 [(2,t116474),(4,t116475),(7,t116476)])
theorem t77995_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,4,0,8,3] [] [] t77995 = true := by
  dsimp only [t77995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116473_ok,t116474_ok,t116475_ok,t116476_ok]
  decide +kernel
def t77994 : CertTree := (.branch false t116469 [(2,t116470),(4,t116471),(8,t116472)])
theorem t77994_ok : checkTreeNode 11 72 10 [1,6,0,2,0,5,4,8,0,3] [] [] t77994 = true := by
  dsimp only [t77994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116469_ok,t116470_ok,t116471_ok,t116472_ok]
  decide +kernel
def t77993 : CertTree := (.advance 3 5 t116468)
theorem t77993_ok : checkTreeNode 11 72 10 [1,6,0,2,8,5,4,0,0,3] [] [] t77993 = true := by
  dsimp only [t77993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116468_ok]
  decide +kernel
def t77992 : CertTree := (.advance 2 4 t116467)
theorem t77992_ok : checkTreeNode 11 72 10 [1,6,8,2,0,5,4,0,0,3] [] [] t77992 = true := by
  dsimp only [t77992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116467_ok]
  decide +kernel
def t77991 : CertTree := (.branch false t116463 [(1,t116464),(2,t116465),(5,t116466)])
theorem t77991_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,4,8,6,3] [] [] t77991 = true := by
  dsimp only [t77991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116463_ok,t116464_ok,t116465_ok,t116466_ok]
  decide +kernel
def t77990 : CertTree := (.branch false t116459 [(1,t116460),(2,t116461),(7,t116462)])
theorem t77990_ok : checkTreeNode 11 72 10 [1,0,0,2,5,8,4,0,6,3] [] [] t77990 = true := by
  dsimp only [t77990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116459_ok,t116460_ok,t116461_ok,t116462_ok]
  decide +kernel
def t77989 : CertTree := (.advance 2 4 t116458)
theorem t77989_ok : checkTreeNode 11 72 10 [1,0,8,2,5,0,4,0,6,3] [] [] t77989 = true := by
  dsimp only [t77989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116458_ok]
  decide +kernel
def t77988 : CertTree := (.conflictDup 4 6 7 9)
theorem t77988_ok : checkTreeNode 11 72 10 [1,0,0,2,5,9,4,6,8,3] [] [] t77988 = true := by
  decide +kernel
def t77987 : CertTree := (.conflictDup 2 4 8 10)
theorem t77987_ok : checkTreeNode 11 72 10 [1,0,9,2,5,0,4,6,8,3] [] [] t77987 = true := by
  decide +kernel
def t77986 : CertTree := (.conflictDup 0 2 6 8)
theorem t77986_ok : checkTreeNode 11 72 10 [1,9,0,2,5,0,4,6,8,3] [] [] t77986 = true := by
  decide +kernel
def t77985 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t77985_ok : checkTreeNode 11 72 10 [1,0,0,2,5,0,4,6,8,3] [9] [] t77985 = true := by
  decide +kernel
def t77984 : CertTree := (.advance 6 8 t116457)
theorem t77984_ok : checkTreeNode 11 72 10 [1,8,0,2,5,0,4,6,0,3] [] [] t77984 = true := by
  dsimp only [t77984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116457_ok]
  decide +kernel
def t77983 : CertTree := (.branch false t116453 [(1,t116454),(4,t116455),(5,t116456)])
theorem t77983_ok : checkTreeNode 11 72 10 [1,0,5,2,0,0,4,8,6,3] [] [] t77983 = true := by
  dsimp only [t77983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116453_ok,t116454_ok,t116455_ok,t116456_ok]
  decide +kernel
def t77982 : CertTree := (.branch false t116449 [(1,t116450),(4,t116451),(7,t116452)])
theorem t77982_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,4,0,6,3] [] [] t77982 = true := by
  dsimp only [t77982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116449_ok,t116450_ok,t116451_ok,t116452_ok]
  decide +kernel
def t77981 : CertTree := (.advance 3 5 t116448)
theorem t77981_ok : checkTreeNode 11 72 10 [1,0,5,2,8,0,4,0,6,3] [] [] t77981 = true := by
  dsimp only [t77981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116448_ok]
  decide +kernel
def t77980 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t77980_ok : checkTreeNode 11 72 10 [1,0,5,2,0,9,4,6,8,3] [] [] t77980 = true := by
  decide +kernel
def t77979 : CertTree := (.conflictDup 3 5 8 10)
theorem t77979_ok : checkTreeNode 11 72 10 [1,0,5,2,9,0,4,6,8,3] [] [] t77979 = true := by
  decide +kernel
def t77978 : CertTree := (.conflictDup 0 4 7 10)
theorem t77978_ok : checkTreeNode 11 72 10 [1,9,5,2,0,0,4,6,8,3] [] [] t77978 = true := by
  decide +kernel
def t77977 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t77977_ok : checkTreeNode 11 72 10 [1,0,5,2,0,0,4,6,8,3] [9] [] t77977 = true := by
  decide +kernel
def t77976 : CertTree := (.conflictDup 5 7 8 10)
theorem t77976_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,4,6,9,3] [] [] t77976 = true := by
  decide +kernel
def t77975 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t77975_ok : checkTreeNode 11 72 10 [1,0,5,2,9,8,4,6,0,3] [] [] t77975 = true := by
  decide +kernel
def t77974 : CertTree := (.conflictDup 0 2 6 8)
theorem t77974_ok : checkTreeNode 11 72 10 [1,9,5,2,0,8,4,6,0,3] [] [] t77974 = true := by
  decide +kernel
def t77973 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77973_ok : checkTreeNode 11 72 10 [1,0,5,2,0,8,4,6,0,3] [9] [] t77973 = true := by
  decide +kernel
def t77972 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t77972_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,4,9,8,3] [] [] t77972 = true := by
  decide +kernel
def t77971 : CertTree := (.conflictDup 3 5 8 10)
theorem t77971_ok : checkTreeNode 11 72 10 [1,0,5,2,9,6,4,0,8,3] [] [] t77971 = true := by
  decide +kernel
def t77970 : CertTree := (.conflictDup 0 2 5 7)
theorem t77970_ok : checkTreeNode 11 72 10 [1,9,5,2,0,6,4,0,8,3] [] [] t77970 = true := by
  decide +kernel
def t77969 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t77969_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,4,0,8,3] [9] [] t77969 = true := by
  decide +kernel
def t77968 : CertTree := (.conflictDup 6 8 8 10)
theorem t77968_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,4,8,9,3] [] [] t77968 = true := by
  decide +kernel
def t77967 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t77967_ok : checkTreeNode 11 72 10 [1,0,5,2,9,6,4,8,0,3] [] [] t77967 = true := by
  decide +kernel
def t77966 : CertTree := (.conflictDup 0 2 5 7)
theorem t77966_ok : checkTreeNode 11 72 10 [1,9,5,2,0,6,4,8,0,3] [] [] t77966 = true := by
  decide +kernel
def t77965 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t77965_ok : checkTreeNode 11 72 10 [1,0,5,2,0,6,4,8,0,3] [9] [] t77965 = true := by
  decide +kernel
def t44700 : CertTree := (.advance 6 8 t78005)
theorem t44700_ok : checkTreeNode 11 72 9 [1,7,0,2,0,6,4,5,0,3] [] [] t44700 = true := by
  dsimp only [t44700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78005_ok]
  decide +kernel
def t44699 : CertTree := (.advance 6 8 t78004)
theorem t44699_ok : checkTreeNode 11 72 9 [1,0,0,2,6,0,4,5,7,3] [] [] t44699 = true := by
  dsimp only [t44699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78004_ok]
  decide +kernel
def t44698 : CertTree := (.advance 6 8 t78003)
theorem t44698_ok : checkTreeNode 11 72 9 [1,0,6,2,0,7,4,5,0,3] [] [] t44698 = true := by
  dsimp only [t44698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78003_ok]
  decide +kernel
def t44697 : CertTree := (.advance 6 8 t78002)
theorem t44697_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,4,5,8,3] [] [] t44697 = true := by
  dsimp only [t44697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78002_ok]
  decide +kernel
def t44696 : CertTree := (.advance 6 8 t78001)
theorem t44696_ok : checkTreeNode 11 72 9 [1,6,0,2,0,8,4,5,0,3] [] [] t44696 = true := by
  dsimp only [t44696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78001_ok]
  decide +kernel
def t44695 : CertTree := (.advance 6 8 t78000)
theorem t44695_ok : checkTreeNode 11 72 9 [1,6,0,2,8,0,4,5,0,3] [] [] t44695 = true := by
  dsimp only [t44695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78000_ok]
  decide +kernel
def t44694 : CertTree := (.advance 6 8 t77999)
theorem t44694_ok : checkTreeNode 11 72 9 [1,6,8,2,0,0,4,5,0,3] [] [] t44694 = true := by
  dsimp only [t44694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77999_ok]
  decide +kernel
def t44693 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t44693_ok : checkTreeNode 11 72 9 [1,6,0,2,0,0,4,5,0,3] [8] [] t44693 = true := by
  decide +kernel
def t44692 : CertTree := (.advance 5 7 t77998)
theorem t44692_ok : checkTreeNode 11 72 9 [1,7,0,2,0,5,4,6,0,3] [] [] t44692 = true := by
  dsimp only [t44692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77998_ok]
  decide +kernel
def t44691 : CertTree := (.advance 5 7 t77997)
theorem t44691_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,4,0,7,3] [] [] t44691 = true := by
  dsimp only [t44691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77997_ok]
  decide +kernel
def t44690 : CertTree := (.advance 5 7 t77996)
theorem t44690_ok : checkTreeNode 11 72 9 [1,0,6,2,0,5,4,7,0,3] [] [] t44690 = true := by
  dsimp only [t44690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77996_ok]
  decide +kernel
def t44689 : CertTree := (.advance 5 7 t77995)
theorem t44689_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,4,0,8,3] [] [] t44689 = true := by
  dsimp only [t44689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77995_ok]
  decide +kernel
def t44688 : CertTree := (.advance 5 7 t77994)
theorem t44688_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,4,8,0,3] [] [] t44688 = true := by
  dsimp only [t44688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77994_ok]
  decide +kernel
def t44687 : CertTree := (.advance 5 7 t77993)
theorem t44687_ok : checkTreeNode 11 72 9 [1,6,0,2,8,5,4,0,0,3] [] [] t44687 = true := by
  dsimp only [t44687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77993_ok]
  decide +kernel
def t44686 : CertTree := (.advance 5 7 t77992)
theorem t44686_ok : checkTreeNode 11 72 9 [1,6,8,2,0,5,4,0,0,3] [] [] t44686 = true := by
  dsimp only [t44686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77992_ok]
  decide +kernel
def t44685 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t44685_ok : checkTreeNode 11 72 9 [1,6,0,2,0,5,4,0,0,3] [8] [] t44685 = true := by
  decide +kernel
def t44684 : CertTree := (.advance 8 10 t77991)
theorem t44684_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,4,8,6,3] [] [] t44684 = true := by
  dsimp only [t44684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77991_ok]
  decide +kernel
def t44683 : CertTree := (.advance 8 10 t77990)
theorem t44683_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,4,0,6,3] [] [] t44683 = true := by
  dsimp only [t44683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77990_ok]
  decide +kernel
def t44682 : CertTree := (.advance 8 10 t77989)
theorem t44682_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,4,0,6,3] [] [] t44682 = true := by
  dsimp only [t44682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77989_ok]
  decide +kernel
def t44681 : CertTree := (.conflictDup 0 2 8 10)
theorem t44681_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,4,0,6,3] [] [] t44681 = true := by
  decide +kernel
def t44680 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t44680_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,4,0,6,3] [8] [] t44680 = true := by
  decide +kernel
def t44679 : CertTree := (.branch false t77985 [(1,t77986),(2,t77987),(5,t77988)])
theorem t44679_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,4,6,8,3] [] [] t44679 = true := by
  dsimp only [t44679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77985_ok,t77986_ok,t77987_ok,t77988_ok]
  decide +kernel
def t44678 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t44678_ok : checkTreeNode 11 72 9 [1,0,0,2,5,8,4,6,0,3] [] [] t44678 = true := by
  decide +kernel
def t44677 : CertTree := (.conflictDup 2 4 6 8)
theorem t44677_ok : checkTreeNode 11 72 9 [1,0,8,2,5,0,4,6,0,3] [] [] t44677 = true := by
  decide +kernel
def t44676 : CertTree := (.advance 0 2 t77984)
theorem t44676_ok : checkTreeNode 11 72 9 [1,8,0,2,5,0,4,6,0,3] [] [] t44676 = true := by
  dsimp only [t44676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77984_ok]
  decide +kernel
def t44675 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t44675_ok : checkTreeNode 11 72 9 [1,0,0,2,5,0,4,6,0,3] [8] [] t44675 = true := by
  decide +kernel
def t44674 : CertTree := (.advance 8 10 t77983)
theorem t44674_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,4,8,6,3] [] [] t44674 = true := by
  dsimp only [t44674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77983_ok]
  decide +kernel
def t44673 : CertTree := (.advance 8 10 t77982)
theorem t44673_ok : checkTreeNode 11 72 9 [1,0,5,2,0,8,4,0,6,3] [] [] t44673 = true := by
  dsimp only [t44673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77982_ok]
  decide +kernel
def t44672 : CertTree := (.advance 8 10 t77981)
theorem t44672_ok : checkTreeNode 11 72 9 [1,0,5,2,8,0,4,0,6,3] [] [] t44672 = true := by
  dsimp only [t44672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77981_ok]
  decide +kernel
def t44671 : CertTree := (.conflictDup 0 2 8 10)
theorem t44671_ok : checkTreeNode 11 72 9 [1,8,5,2,0,0,4,0,6,3] [] [] t44671 = true := by
  decide +kernel
def t44670 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t44670_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,4,0,6,3] [8] [] t44670 = true := by
  decide +kernel
def t44669 : CertTree := (.branch false t77977 [(1,t77978),(4,t77979),(5,t77980)])
theorem t44669_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,4,6,8,3] [] [] t44669 = true := by
  dsimp only [t44669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77977_ok,t77978_ok,t77979_ok,t77980_ok]
  decide +kernel
def t44668 : CertTree := (.branch false t77973 [(1,t77974),(4,t77975),(8,t77976)])
theorem t44668_ok : checkTreeNode 11 72 9 [1,0,5,2,0,8,4,6,0,3] [] [] t44668 = true := by
  dsimp only [t44668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77973_ok,t77974_ok,t77975_ok,t77976_ok]
  decide +kernel
def t44667 : CertTree := (.conflictDup 3 5 6 8)
theorem t44667_ok : checkTreeNode 11 72 9 [1,0,5,2,8,0,4,6,0,3] [] [] t44667 = true := by
  decide +kernel
def t44666 : CertTree := (.dual 4 [(1,p 0x5494a07962948),(1,p 0x94a47962948)] [])
theorem t44666_ok : checkTreeNode 11 72 9 [1,8,5,2,0,0,4,6,0,3] [] [] t44666 = true := by
  decide +kernel
def t44665 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t44665_ok : checkTreeNode 11 72 9 [1,0,5,2,0,0,4,6,0,3] [8] [] t44665 = true := by
  decide +kernel
def t44664 : CertTree := (.branch false t77969 [(1,t77970),(4,t77971),(7,t77972)])
theorem t44664_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,4,0,8,3] [] [] t44664 = true := by
  dsimp only [t44664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77969_ok,t77970_ok,t77971_ok,t77972_ok]
  decide +kernel
def t44663 : CertTree := (.branch false t77965 [(1,t77966),(4,t77967),(8,t77968)])
theorem t44663_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,4,8,0,3] [] [] t44663 = true := by
  dsimp only [t44663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77965_ok,t77966_ok,t77967_ok,t77968_ok]
  decide +kernel
def t44662 : CertTree := (.conflictDup 3 5 5 7)
theorem t44662_ok : checkTreeNode 11 72 9 [1,0,5,2,8,6,4,0,0,3] [] [] t44662 = true := by
  decide +kernel
def t44661 : CertTree := (.dual 2 [(1,p 0x5512107162948)] [])
theorem t44661_ok : checkTreeNode 11 72 9 [1,8,5,2,0,6,4,0,0,3] [] [] t44661 = true := by
  decide +kernel
def t44660 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t44660_ok : checkTreeNode 11 72 9 [1,0,5,2,0,6,4,0,0,3] [8] [] t44660 = true := by
  decide +kernel
def t21929 : CertTree := (.conflictDup 5 7 8 10)
theorem t21929_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,4,5,7,3] [] [] t21929 = true := by
  decide +kernel
def t21928 : CertTree := (.conflictDup 3 5 6 8)
theorem t21928_ok : checkTreeNode 11 72 8 [1,0,0,2,7,6,4,5,0,3] [] [] t21928 = true := by
  decide +kernel
def t21927 : CertTree := (.conflictDup 2 4 6 8)
theorem t21927_ok : checkTreeNode 11 72 8 [1,0,7,2,0,6,4,5,0,3] [] [] t21927 = true := by
  decide +kernel
def t21926 : CertTree := (.advance 0 2 t44700)
theorem t21926_ok : checkTreeNode 11 72 8 [1,7,0,2,0,6,4,5,0,3] [] [] t21926 = true := by
  dsimp only [t21926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44700_ok]
  decide +kernel
def t21925 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21925_ok : checkTreeNode 11 72 8 [1,0,0,2,0,6,4,5,0,3] [7] [] t21925 = true := by
  decide +kernel
def t21924 : CertTree := (.advance 3 5 t44699)
theorem t21924_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,4,5,7,3] [] [] t21924 = true := by
  dsimp only [t21924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44699_ok]
  decide +kernel
def t21923 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t21923_ok : checkTreeNode 11 72 8 [1,0,0,2,6,7,4,5,0,3] [] [] t21923 = true := by
  decide +kernel
def t21922 : CertTree := (.conflictDup 2 4 6 8)
theorem t21922_ok : checkTreeNode 11 72 8 [1,0,7,2,6,0,4,5,0,3] [] [] t21922 = true := by
  decide +kernel
def t21921 : CertTree := (.conflictDup 0 2 3 5)
theorem t21921_ok : checkTreeNode 11 72 8 [1,7,0,2,6,0,4,5,0,3] [] [] t21921 = true := by
  decide +kernel
def t21920 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t21920_ok : checkTreeNode 11 72 8 [1,0,0,2,6,0,4,5,0,3] [7] [] t21920 = true := by
  decide +kernel
def t21919 : CertTree := (.dual 10002 [(714,p 0x99e314814a3122082),(715,p 0x89a314814a3122082),(714,p 0x796294814a30a1082)] [])
theorem t21919_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,4,5,7,3] [] [] t21919 = true := by
  decide +kernel
def t21918 : CertTree := (.advance 2 4 t44698)
theorem t21918_ok : checkTreeNode 11 72 8 [1,0,6,2,0,7,4,5,0,3] [] [] t21918 = true := by
  dsimp only [t21918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44698_ok]
  decide +kernel
def t21917 : CertTree := (.conflictDup 3 5 6 8)
theorem t21917_ok : checkTreeNode 11 72 8 [1,0,6,2,7,0,4,5,0,3] [] [] t21917 = true := by
  decide +kernel
def t21916 : CertTree := (.conflictDup 0 2 2 4)
theorem t21916_ok : checkTreeNode 11 72 8 [1,7,6,2,0,0,4,5,0,3] [] [] t21916 = true := by
  decide +kernel
def t21915 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t21915_ok : checkTreeNode 11 72 8 [1,0,6,2,0,0,4,5,0,3] [7] [] t21915 = true := by
  decide +kernel
def t21914 : CertTree := (.branch false t44693 [(2,t44694),(4,t44695),(5,t44696),(8,t44697)])
theorem t21914_ok : checkTreeNode 11 72 8 [1,6,0,2,0,0,4,5,0,3] [] [] t21914 = true := by
  dsimp only [t21914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44693_ok,t44694_ok,t44695_ok,t44696_ok,t44697_ok]
  decide +kernel
def t21913 : CertTree := (.conflictDup 6 8 8 10)
theorem t21913_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,4,6,7,3] [] [] t21913 = true := by
  decide +kernel
def t21912 : CertTree := (.conflictDup 3 5 5 7)
theorem t21912_ok : checkTreeNode 11 72 8 [1,0,0,2,7,5,4,6,0,3] [] [] t21912 = true := by
  decide +kernel
def t21911 : CertTree := (.conflictDup 2 4 5 7)
theorem t21911_ok : checkTreeNode 11 72 8 [1,0,7,2,0,5,4,6,0,3] [] [] t21911 = true := by
  decide +kernel
def t21910 : CertTree := (.advance 0 2 t44692)
theorem t21910_ok : checkTreeNode 11 72 8 [1,7,0,2,0,5,4,6,0,3] [] [] t21910 = true := by
  dsimp only [t21910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44692_ok]
  decide +kernel
def t21909 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t21909_ok : checkTreeNode 11 72 8 [1,0,0,2,0,5,4,6,0,3] [7] [] t21909 = true := by
  decide +kernel
def t21908 : CertTree := (.advance 2 4 t44691)
theorem t21908_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,4,0,7,3] [] [] t21908 = true := by
  dsimp only [t21908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44691_ok]
  decide +kernel
def t21907 : CertTree := (.advance 2 4 t44690)
theorem t21907_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,4,7,0,3] [] [] t21907 = true := by
  dsimp only [t21907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44690_ok]
  decide +kernel
def t21906 : CertTree := (.conflictDup 3 5 5 7)
theorem t21906_ok : checkTreeNode 11 72 8 [1,0,6,2,7,5,4,0,0,3] [] [] t21906 = true := by
  decide +kernel
def t21905 : CertTree := (.conflictDup 0 2 2 4)
theorem t21905_ok : checkTreeNode 11 72 8 [1,7,6,2,0,5,4,0,0,3] [] [] t21905 = true := by
  decide +kernel
def t21904 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t21904_ok : checkTreeNode 11 72 8 [1,0,6,2,0,5,4,0,0,3] [7] [] t21904 = true := by
  decide +kernel
def t21903 : CertTree := (.branch false t44685 [(2,t44686),(4,t44687),(7,t44688),(8,t44689)])
theorem t21903_ok : checkTreeNode 11 72 8 [1,6,0,2,0,5,4,0,0,3] [] [] t21903 = true := by
  dsimp only [t21903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44685_ok,t44686_ok,t44687_ok,t44688_ok,t44689_ok]
  decide +kernel
def t21902 : CertTree := (.branch false t44680 [(1,t44681),(2,t44682),(5,t44683),(7,t44684)])
theorem t21902_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,4,0,6,3] [] [] t21902 = true := by
  dsimp only [t21902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44680_ok,t44681_ok,t44682_ok,t44683_ok,t44684_ok]
  decide +kernel
def t21901 : CertTree := (.branch false t44675 [(1,t44676),(2,t44677),(5,t44678),(8,t44679)])
theorem t21901_ok : checkTreeNode 11 72 8 [1,0,0,2,5,0,4,6,0,3] [] [] t21901 = true := by
  dsimp only [t21901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44675_ok,t44676_ok,t44677_ok,t44678_ok,t44679_ok]
  decide +kernel
def t21900 : CertTree := (.branch false t44670 [(1,t44671),(4,t44672),(5,t44673),(7,t44674)])
theorem t21900_ok : checkTreeNode 11 72 8 [1,0,5,2,0,0,4,0,6,3] [] [] t21900 = true := by
  dsimp only [t21900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44670_ok,t44671_ok,t44672_ok,t44673_ok,t44674_ok]
  decide +kernel
def t21899 : CertTree := (.branch false t44665 [(1,t44666),(4,t44667),(5,t44668),(8,t44669)])
theorem t21899_ok : checkTreeNode 11 72 8 [1,0,5,2,0,0,4,6,0,3] [] [] t21899 = true := by
  dsimp only [t21899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44665_ok,t44666_ok,t44667_ok,t44668_ok,t44669_ok]
  decide +kernel
def t21898 : CertTree := (.branch false t44660 [(1,t44661),(4,t44662),(7,t44663),(8,t44664)])
theorem t21898_ok : checkTreeNode 11 72 8 [1,0,5,2,0,6,4,0,0,3] [] [] t21898 = true := by
  dsimp only [t21898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44660_ok,t44661_ok,t44662_ok,t44663_ok,t44664_ok]
  decide +kernel
def t8301 : CertTree := (.conflictDup 6 8 8 10)
theorem t8301_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,5,6,3] [] [] t8301 = true := by
  decide +kernel
def t8300 : CertTree := (.branch false t21925 [(1,t21926),(2,t21927),(4,t21928),(8,t21929)])
theorem t8300_ok : checkTreeNode 11 72 7 [1,0,0,2,0,6,4,5,0,3] [] [] t8300 = true := by
  dsimp only [t8300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21925_ok,t21926_ok,t21927_ok,t21928_ok,t21929_ok]
  decide +kernel
def t8299 : CertTree := (.branch false t21920 [(1,t21921),(2,t21922),(5,t21923),(8,t21924)])
theorem t8299_ok : checkTreeNode 11 72 7 [1,0,0,2,6,0,4,5,0,3] [] [] t8299 = true := by
  dsimp only [t8299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21920_ok,t21921_ok,t21922_ok,t21923_ok,t21924_ok]
  decide +kernel
def t8298 : CertTree := (.branch false t21915 [(1,t21916),(4,t21917),(5,t21918),(8,t21919)])
theorem t8298_ok : checkTreeNode 11 72 7 [1,0,6,2,0,0,4,5,0,3] [] [] t8298 = true := by
  dsimp only [t8298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21915_ok,t21916_ok,t21917_ok,t21918_ok,t21919_ok]
  decide +kernel
def t8297 : CertTree := (.advance 0 2 t21914)
theorem t8297_ok : checkTreeNode 11 72 7 [1,6,0,2,0,0,4,5,0,3] [] [] t8297 = true := by
  dsimp only [t8297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21914_ok]
  decide +kernel
def t8296 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8296_ok : checkTreeNode 11 72 7 [1,0,0,2,0,0,4,5,0,3] [6] [] t8296 = true := by
  decide +kernel
def t8295 : CertTree := (.conflictDup 5 7 8 10)
theorem t8295_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,4,0,6,3] [] [] t8295 = true := by
  decide +kernel
def t8294 : CertTree := (.branch false t21909 [(1,t21910),(2,t21911),(4,t21912),(8,t21913)])
theorem t8294_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,4,6,0,3] [] [] t8294 = true := by
  dsimp only [t8294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21909_ok,t21910_ok,t21911_ok,t21912_ok,t21913_ok]
  decide +kernel
def t8293 : CertTree := (.dual 9999 [(118,p 0xaaa520e290614828a41079a3082),(558,p 0xaaa520e290610828841069a3082),(883,p 0x54942048a1082),(323,p 0x1521080a1082),(412,p 0x29290a1082)] [])
theorem t8293_ok : checkTreeNode 11 72 7 [1,0,0,2,6,5,4,0,0,3] [] [] t8293 = true := by
  decide +kernel
def t8292 : CertTree := (.branch false t21904 [(1,t21905),(4,t21906),(7,t21907),(8,t21908)])
theorem t8292_ok : checkTreeNode 11 72 7 [1,0,6,2,0,5,4,0,0,3] [] [] t8292 = true := by
  dsimp only [t8292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21904_ok,t21905_ok,t21906_ok,t21907_ok,t21908_ok]
  decide +kernel
def t8291 : CertTree := (.advance 0 2 t21903)
theorem t8291_ok : checkTreeNode 11 72 7 [1,6,0,2,0,5,4,0,0,3] [] [] t8291 = true := by
  dsimp only [t8291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21903_ok]
  decide +kernel
def t8290 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t8290_ok : checkTreeNode 11 72 7 [1,0,0,2,0,5,4,0,0,3] [6] [] t8290 = true := by
  decide +kernel
def t8289 : CertTree := (.advance 3 5 t21902)
theorem t8289_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,4,0,6,3] [] [] t8289 = true := by
  dsimp only [t8289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21902_ok]
  decide +kernel
def t8288 : CertTree := (.advance 3 5 t21901)
theorem t8288_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,4,6,0,3] [] [] t8288 = true := by
  dsimp only [t8288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21901_ok]
  decide +kernel
def t8287 : CertTree := (.dual 9999 [(118,p 0xaaa520e290614828a41079a3082),(558,p 0xaaa520e290610828841069a3082),(883,p 0x54942048a1082),(323,p 0x1521080a1082),(412,p 0x29290a1082)] [])
theorem t8287_ok : checkTreeNode 11 72 7 [1,0,0,2,5,6,4,0,0,3] [] [] t8287 = true := by
  decide +kernel
def t8286 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8286_ok : checkTreeNode 11 72 7 [1,0,6,2,5,0,4,0,0,3] [] [] t8286 = true := by
  decide +kernel
def t8285 : CertTree := (.conflictDup 0 2 3 5)
theorem t8285_ok : checkTreeNode 11 72 7 [1,6,0,2,5,0,4,0,0,3] [] [] t8285 = true := by
  decide +kernel
def t8284 : CertTree := (.dual 10002 [(154,p 0x1554a41ca94628a3107962882),(923,p 0x1554a41c89062873105962882),(154,p 0x55121070a1082),(1077,p 0x94a41084)] [])
theorem t8284_ok : checkTreeNode 11 72 7 [1,0,0,2,5,0,4,0,0,3] [6] [] t8284 = true := by
  decide +kernel
def t8283 : CertTree := (.advance 2 4 t21900)
theorem t8283_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,4,0,6,3] [] [] t8283 = true := by
  dsimp only [t8283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21900_ok]
  decide +kernel
def t8282 : CertTree := (.advance 2 4 t21899)
theorem t8282_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,4,6,0,3] [] [] t8282 = true := by
  dsimp only [t8282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21899_ok]
  decide +kernel
def t8281 : CertTree := (.advance 2 4 t21898)
theorem t8281_ok : checkTreeNode 11 72 7 [1,0,5,2,0,6,4,0,0,3] [] [] t8281 = true := by
  dsimp only [t8281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21898_ok]
  decide +kernel
def t8280 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8280_ok : checkTreeNode 11 72 7 [1,0,5,2,6,0,4,0,0,3] [] [] t8280 = true := by
  decide +kernel
def t8279 : CertTree := (.conflictDup 0 2 2 4)
theorem t8279_ok : checkTreeNode 11 72 7 [1,6,5,2,0,0,4,0,0,3] [] [] t8279 = true := by
  decide +kernel
def t8278 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a3162882),(2,p 0x1554a41c89e314814a3122082),(2,p 0x2a52103cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t8278_ok : checkTreeNode 11 72 7 [1,0,5,2,0,0,4,0,0,3] [6] [] t8278 = true := by
  decide +kernel
def t2453 : CertTree := (.branch false t8296 [(1,t8297),(2,t8298),(4,t8299),(5,t8300),(8,t8301)])
theorem t2453_ok : checkTreeNode 11 72 6 [1,0,0,2,0,0,4,5,0,3] [] [] t2453 = true := by
  dsimp only [t2453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8296_ok,t8297_ok,t8298_ok,t8299_ok,t8300_ok,t8301_ok]
  decide +kernel
def t2452 : CertTree := (.branch false t8290 [(1,t8291),(2,t8292),(4,t8293),(7,t8294),(8,t8295)])
theorem t2452_ok : checkTreeNode 11 72 6 [1,0,0,2,0,5,4,0,0,3] [] [] t2452 = true := by
  dsimp only [t2452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8290_ok,t8291_ok,t8292_ok,t8293_ok,t8294_ok,t8295_ok]
  decide +kernel
def t2451 : CertTree := (.branch false t8284 [(1,t8285),(2,t8286),(5,t8287),(7,t8288),(8,t8289)])
theorem t2451_ok : checkTreeNode 11 72 6 [1,0,0,2,5,0,4,0,0,3] [] [] t2451 = true := by
  dsimp only [t2451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8284_ok,t8285_ok,t8286_ok,t8287_ok,t8288_ok,t8289_ok]
  decide +kernel
def t2450 : CertTree := (.branch false t8278 [(1,t8279),(4,t8280),(5,t8281),(7,t8282),(8,t8283)])
theorem t2450_ok : checkTreeNode 11 72 6 [1,0,5,2,0,0,4,0,0,3] [] [] t2450 = true := by
  dsimp only [t2450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8278_ok,t8279_ok,t8280_ok,t8281_ok,t8282_ok,t8283_ok]
  decide +kernel
end Pure11L72
