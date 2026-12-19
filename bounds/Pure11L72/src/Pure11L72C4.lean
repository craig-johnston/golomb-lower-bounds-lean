import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215697 : CertTree := (.conflictDup 5 7 7 9)
theorem t215697_ok : checkTreeNode 11 72 14 [5,1,0,2,8,13,3,9,7,4] [] [] t215697 = true := by
  decide +kernel
def t215696 : CertTree := (.conflictDup 1 4 7 9)
theorem t215696_ok : checkTreeNode 11 72 14 [5,1,13,2,8,0,3,9,7,4] [] [] t215696 = true := by
  decide +kernel
def t215695 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215695_ok : checkTreeNode 11 72 14 [5,1,0,2,8,0,3,9,7,4] [13] [] t215695 = true := by
  decide +kernel
def t215694 : CertTree := (.conflictDup 4 7 7 9)
theorem t215694_ok : checkTreeNode 11 72 14 [5,1,0,2,8,9,3,13,7,4] [] [] t215694 = true := by
  decide +kernel
def t215693 : CertTree := (.conflictDup 0 3 3 6)
theorem t215693_ok : checkTreeNode 11 72 14 [5,1,13,2,8,9,3,0,7,4] [] [] t215693 = true := by
  decide +kernel
def t215692 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215692_ok : checkTreeNode 11 72 14 [5,1,0,2,8,9,3,0,7,4] [13] [] t215692 = true := by
  decide +kernel
def t215691 : CertTree := (.conflictDup 4 6 6 10)
theorem t215691_ok : checkTreeNode 11 72 14 [5,1,0,2,9,13,3,7,8,4] [] [] t215691 = true := by
  decide +kernel
def t215690 : CertTree := (.conflictDup 0 3 7 10)
theorem t215690_ok : checkTreeNode 11 72 14 [5,1,13,2,9,0,3,7,8,4] [] [] t215690 = true := by
  decide +kernel
def t215689 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t215689_ok : checkTreeNode 11 72 14 [5,1,0,2,9,0,3,7,8,4] [13] [] t215689 = true := by
  decide +kernel
def t198892 : CertTree := (.branch false t215695 [(2,t215696),(5,t215697)])
theorem t198892_ok : checkTreeNode 11 72 13 [5,1,0,2,8,0,3,9,7,4] [] [] t198892 = true := by
  dsimp only [t198892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215695_ok,t215696_ok,t215697_ok]
  decide +kernel
def t198891 : CertTree := (.branch false t215692 [(2,t215693),(7,t215694)])
theorem t198891_ok : checkTreeNode 11 72 13 [5,1,0,2,8,9,3,0,7,4] [] [] t198891 = true := by
  dsimp only [t198891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215692_ok,t215693_ok,t215694_ok]
  decide +kernel
def t198890 : CertTree := (.branch false t215689 [(2,t215690),(5,t215691)])
theorem t198890_ok : checkTreeNode 11 72 13 [5,1,0,2,9,0,3,7,8,4] [] [] t198890 = true := by
  dsimp only [t198890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215689_ok,t215690_ok,t215691_ok]
  decide +kernel
def t171438 : CertTree := (.advance 6 8 t198892)
theorem t171438_ok : checkTreeNode 11 72 12 [5,1,0,2,8,0,3,9,7,4] [] [] t171438 = true := by
  dsimp only [t171438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198892_ok]
  decide +kernel
def t171437 : CertTree := (.advance 5 7 t198891)
theorem t171437_ok : checkTreeNode 11 72 12 [5,1,0,2,8,9,3,0,7,4] [] [] t171437 = true := by
  dsimp only [t171437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198891_ok]
  decide +kernel
def t171436 : CertTree := (.advance 8 10 t198890)
theorem t171436_ok : checkTreeNode 11 72 12 [5,1,0,2,9,0,3,7,8,4] [] [] t171436 = true := by
  dsimp only [t171436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198890_ok]
  decide +kernel
def t159105 : CertTree := (.conflictDup 5 7 8 10)
theorem t159105_ok : checkTreeNode 11 72 12 [1,8,0,7,6,11,3,2,10,4] [] [] t159105 = true := by
  decide +kernel
def t159104 : CertTree := (.conflictDup 1 3 6 10)
theorem t159104_ok : checkTreeNode 11 72 12 [1,8,11,7,6,0,3,2,10,4] [] [] t159104 = true := by
  decide +kernel
def t159103 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159103_ok : checkTreeNode 11 72 12 [1,8,0,7,6,0,3,2,10,4] [11] [] t159103 = true := by
  decide +kernel
def t159102 : CertTree := (.conflictDup 2 4 7 10)
theorem t159102_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,3,2,11,4] [] [] t159102 = true := by
  decide +kernel
def t159101 : CertTree := (.conflictDup 2 4 4 6)
theorem t159101_ok : checkTreeNode 11 72 12 [1,8,10,7,6,11,3,2,0,4] [] [] t159101 = true := by
  decide +kernel
def t159100 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159100_ok : checkTreeNode 11 72 12 [1,8,10,7,6,0,3,2,0,4] [11] [] t159100 = true := by
  decide +kernel
def t159099 : CertTree := (.conflictDup 3 5 8 10)
theorem t159099_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,3,2,11,4] [] [] t159099 = true := by
  decide +kernel
def t159098 : CertTree := (.conflictDup 1 3 4 6)
theorem t159098_ok : checkTreeNode 11 72 12 [1,7,10,9,6,11,3,2,0,4] [] [] t159098 = true := by
  decide +kernel
def t159097 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159097_ok : checkTreeNode 11 72 12 [1,7,10,9,6,0,3,2,0,4] [11] [] t159097 = true := by
  decide +kernel
def t159096 : CertTree := (.conflictDup 5 7 8 10)
theorem t159096_ok : checkTreeNode 11 72 12 [1,8,0,6,7,11,3,2,10,4] [] [] t159096 = true := by
  decide +kernel
def t159095 : CertTree := (.conflictDup 1 3 6 10)
theorem t159095_ok : checkTreeNode 11 72 12 [1,8,11,6,7,0,3,2,10,4] [] [] t159095 = true := by
  decide +kernel
def t159094 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159094_ok : checkTreeNode 11 72 12 [1,8,0,6,7,0,3,2,10,4] [11] [] t159094 = true := by
  decide +kernel
def t159093 : CertTree := (.conflictDup 3 5 7 9)
theorem t159093_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,3,2,11,4] [] [] t159093 = true := by
  decide +kernel
def t159092 : CertTree := (.conflictDup 2 4 5 8)
theorem t159092_ok : checkTreeNode 11 72 12 [1,8,10,6,7,11,3,2,0,4] [] [] t159092 = true := by
  decide +kernel
def t159091 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159091_ok : checkTreeNode 11 72 12 [1,8,10,6,7,0,3,2,0,4] [11] [] t159091 = true := by
  decide +kernel
def t159090 : CertTree := (.conflictDup 3 5 8 10)
theorem t159090_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,3,2,11,4] [] [] t159090 = true := by
  decide +kernel
def t159089 : CertTree := (.conflictDup 2 4 5 8)
theorem t159089_ok : checkTreeNode 11 72 12 [1,7,10,6,9,11,3,2,0,4] [] [] t159089 = true := by
  decide +kernel
def t159088 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159088_ok : checkTreeNode 11 72 12 [1,7,10,6,9,0,3,2,0,4] [11] [] t159088 = true := by
  decide +kernel
def t159087 : CertTree := (.conflictDup 1 3 8 10)
theorem t159087_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,3,2,11,4] [] [] t159087 = true := by
  decide +kernel
def t159086 : CertTree := (.conflictDup 0 3 5 8)
theorem t159086_ok : checkTreeNode 11 72 12 [1,6,9,10,8,11,3,2,0,4] [] [] t159086 = true := by
  decide +kernel
def t159085 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159085_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,3,2,0,4] [11] [] t159085 = true := by
  decide +kernel
def t159084 : CertTree := (.conflictDup 1 3 8 10)
theorem t159084_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,3,2,11,4] [] [] t159084 = true := by
  decide +kernel
def t159083 : CertTree := (.conflictDup 0 3 5 8)
theorem t159083_ok : checkTreeNode 11 72 12 [1,6,9,8,10,11,3,2,0,4] [] [] t159083 = true := by
  decide +kernel
def t159082 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t159082_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,3,2,0,4] [11] [] t159082 = true := by
  decide +kernel
def t135980 : CertTree := (.advance 8 10 t171438)
theorem t135980_ok : checkTreeNode 11 72 11 [5,1,0,2,8,0,3,9,7,4] [] [] t135980 = true := by
  dsimp only [t135980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171438_ok]
  decide +kernel
def t135979 : CertTree := (.advance 8 10 t171437)
theorem t135979_ok : checkTreeNode 11 72 11 [5,1,0,2,8,9,3,0,7,4] [] [] t135979 = true := by
  dsimp only [t135979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171437_ok]
  decide +kernel
def t135978 : CertTree := (.advance 3 5 t171436)
theorem t135978_ok : checkTreeNode 11 72 11 [5,1,0,2,9,0,3,7,8,4] [] [] t135978 = true := by
  dsimp only [t135978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171436_ok]
  decide +kernel
def t122612 : CertTree := (.branch false t159103 [(2,t159104),(5,t159105)])
theorem t122612_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,3,2,10,4] [] [] t122612 = true := by
  dsimp only [t122612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159103_ok,t159104_ok,t159105_ok]
  decide +kernel
def t122611 : CertTree := (.conflictDup 3 5 5 7)
theorem t122611_ok : checkTreeNode 11 72 11 [1,8,0,7,6,10,3,2,0,4] [] [] t122611 = true := by
  decide +kernel
def t122610 : CertTree := (.branch false t159100 [(5,t159101),(8,t159102)])
theorem t122610_ok : checkTreeNode 11 72 11 [1,8,10,7,6,0,3,2,0,4] [] [] t122610 = true := by
  dsimp only [t122610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159100_ok,t159101_ok,t159102_ok]
  decide +kernel
def t122609 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122609_ok : checkTreeNode 11 72 11 [1,8,0,7,6,0,3,2,0,4] [10] [] t122609 = true := by
  decide +kernel
def t122608 : CertTree := (.conflictDup 3 5 6 9)
theorem t122608_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,3,2,10,4] [] [] t122608 = true := by
  decide +kernel
def t122607 : CertTree := (.conflictDup 3 5 5 8)
theorem t122607_ok : checkTreeNode 11 72 11 [1,7,0,9,6,10,3,2,0,4] [] [] t122607 = true := by
  decide +kernel
def t122606 : CertTree := (.branch false t159097 [(5,t159098),(8,t159099)])
theorem t122606_ok : checkTreeNode 11 72 11 [1,7,10,9,6,0,3,2,0,4] [] [] t122606 = true := by
  dsimp only [t122606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159097_ok,t159098_ok,t159099_ok]
  decide +kernel
def t122605 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122605_ok : checkTreeNode 11 72 11 [1,7,0,9,6,0,3,2,0,4] [10] [] t122605 = true := by
  decide +kernel
def t122604 : CertTree := (.conflictDup 1 3 7 10)
theorem t122604_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,3,2,10,4] [] [] t122604 = true := by
  decide +kernel
def t122603 : CertTree := (.conflictDup 1 3 4 6)
theorem t122603_ok : checkTreeNode 11 72 11 [1,7,9,0,6,10,3,2,0,4] [] [] t122603 = true := by
  decide +kernel
def t122602 : CertTree := (.conflictDup 1 3 3 5)
theorem t122602_ok : checkTreeNode 11 72 11 [1,7,9,10,6,0,3,2,0,4] [] [] t122602 = true := by
  decide +kernel
def t122601 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122601_ok : checkTreeNode 11 72 11 [1,7,9,0,6,0,3,2,0,4] [10] [] t122601 = true := by
  decide +kernel
def t122600 : CertTree := (.branch false t159094 [(2,t159095),(5,t159096)])
theorem t122600_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,3,2,10,4] [] [] t122600 = true := by
  dsimp only [t122600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159094_ok,t159095_ok,t159096_ok]
  decide +kernel
def t122599 : CertTree := (.conflictDup 3 5 5 7)
theorem t122599_ok : checkTreeNode 11 72 11 [1,8,0,6,7,10,3,2,0,4] [] [] t122599 = true := by
  decide +kernel
def t122598 : CertTree := (.branch false t159091 [(5,t159092),(8,t159093)])
theorem t122598_ok : checkTreeNode 11 72 11 [1,8,10,6,7,0,3,2,0,4] [] [] t122598 = true := by
  dsimp only [t122598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159091_ok,t159092_ok,t159093_ok]
  decide +kernel
def t122597 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122597_ok : checkTreeNode 11 72 11 [1,8,0,6,7,0,3,2,0,4] [10] [] t122597 = true := by
  decide +kernel
def t122596 : CertTree := (.conflictDup 3 5 6 9)
theorem t122596_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,3,2,10,4] [] [] t122596 = true := by
  decide +kernel
def t122595 : CertTree := (.conflictDup 3 5 5 8)
theorem t122595_ok : checkTreeNode 11 72 11 [1,7,0,6,9,10,3,2,0,4] [] [] t122595 = true := by
  decide +kernel
def t122594 : CertTree := (.branch false t159088 [(5,t159089),(8,t159090)])
theorem t122594_ok : checkTreeNode 11 72 11 [1,7,10,6,9,0,3,2,0,4] [] [] t122594 = true := by
  dsimp only [t122594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159088_ok,t159089_ok,t159090_ok]
  decide +kernel
def t122593 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122593_ok : checkTreeNode 11 72 11 [1,7,0,6,9,0,3,2,0,4] [10] [] t122593 = true := by
  decide +kernel
def t122592 : CertTree := (.conflictDup 1 3 7 10)
theorem t122592_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,3,2,10,4] [] [] t122592 = true := by
  decide +kernel
def t122591 : CertTree := (.conflictDup 2 4 5 8)
theorem t122591_ok : checkTreeNode 11 72 11 [1,7,9,6,0,10,3,2,0,4] [] [] t122591 = true := by
  decide +kernel
def t122590 : CertTree := (.conflictDup 1 3 3 5)
theorem t122590_ok : checkTreeNode 11 72 11 [1,7,9,6,10,0,3,2,0,4] [] [] t122590 = true := by
  decide +kernel
def t122589 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122589_ok : checkTreeNode 11 72 11 [1,7,9,6,0,0,3,2,0,4] [10] [] t122589 = true := by
  decide +kernel
def t122588 : CertTree := (.dual 4 [(1,p 0x22318a24318818c2)] [])
theorem t122588_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,3,2,10,4] [] [] t122588 = true := by
  decide +kernel
def t122587 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t122587_ok : checkTreeNode 11 72 11 [1,6,0,9,8,10,3,2,0,4] [] [] t122587 = true := by
  decide +kernel
def t122586 : CertTree := (.conflictDup 0 3 3 5)
theorem t122586_ok : checkTreeNode 11 72 11 [1,6,10,9,8,0,3,2,0,4] [] [] t122586 = true := by
  decide +kernel
def t122585 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122585_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,3,2,0,4] [10] [] t122585 = true := by
  decide +kernel
def t122584 : CertTree := (.conflictDup 0 3 7 10)
theorem t122584_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,3,2,10,4] [] [] t122584 = true := by
  decide +kernel
def t122583 : CertTree := (.conflictDup 1 3 5 8)
theorem t122583_ok : checkTreeNode 11 72 11 [1,6,9,0,8,10,3,2,0,4] [] [] t122583 = true := by
  decide +kernel
def t122582 : CertTree := (.branch false t159085 [(5,t159086),(8,t159087)])
theorem t122582_ok : checkTreeNode 11 72 11 [1,6,9,10,8,0,3,2,0,4] [] [] t122582 = true := by
  dsimp only [t122582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159085_ok,t159086_ok,t159087_ok]
  decide +kernel
def t122581 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t122581_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,3,2,0,4] [10] [] t122581 = true := by
  decide +kernel
def t122580 : CertTree := (.dual 4 [(1,p 0x22318a24318818c2)] [])
theorem t122580_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,3,2,10,4] [] [] t122580 = true := by
  decide +kernel
def t122579 : CertTree := (.dual 10003 [(714,p 0xa94940a49c524c2c418820c2),(715,p 0x54a4a0524e2c418820c2)] [])
theorem t122579_ok : checkTreeNode 11 72 11 [1,6,0,8,9,10,3,2,0,4] [] [] t122579 = true := by
  decide +kernel
def t122578 : CertTree := (.conflictDup 0 3 3 5)
theorem t122578_ok : checkTreeNode 11 72 11 [1,6,10,8,9,0,3,2,0,4] [] [] t122578 = true := by
  decide +kernel
def t122577 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t122577_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,3,2,0,4] [10] [] t122577 = true := by
  decide +kernel
def t122576 : CertTree := (.conflictDup 0 3 7 10)
theorem t122576_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,3,2,10,4] [] [] t122576 = true := by
  decide +kernel
def t122575 : CertTree := (.conflictDup 1 3 5 8)
theorem t122575_ok : checkTreeNode 11 72 11 [1,6,9,8,0,10,3,2,0,4] [] [] t122575 = true := by
  decide +kernel
def t122574 : CertTree := (.branch false t159082 [(5,t159083),(8,t159084)])
theorem t122574_ok : checkTreeNode 11 72 11 [1,6,9,8,10,0,3,2,0,4] [] [] t122574 = true := by
  dsimp only [t122574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159082_ok,t159083_ok,t159084_ok]
  decide +kernel
def t122573 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t122573_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,3,2,0,4] [10] [] t122573 = true := by
  decide +kernel
def t97145 : CertTree := (.advance 3 5 t135980)
theorem t97145_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,3,9,7,4] [] [] t97145 = true := by
  dsimp only [t97145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135980_ok]
  decide +kernel
def t97144 : CertTree := (.advance 3 5 t135979)
theorem t97144_ok : checkTreeNode 11 72 10 [5,1,0,2,8,9,3,0,7,4] [] [] t97144 = true := by
  dsimp only [t97144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135979_ok]
  decide +kernel
def t97143 : CertTree := (.conflictDup 2 4 8 10)
theorem t97143_ok : checkTreeNode 11 72 10 [5,1,9,2,8,0,3,0,7,4] [] [] t97143 = true := by
  decide +kernel
def t97142 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t97142_ok : checkTreeNode 11 72 10 [5,1,0,2,8,0,3,0,7,4] [9] [] t97142 = true := by
  decide +kernel
def t97141 : CertTree := (.conflictDup 5 7 8 10)
theorem t97141_ok : checkTreeNode 11 72 10 [5,1,0,2,0,9,3,7,8,4] [] [] t97141 = true := by
  decide +kernel
def t97140 : CertTree := (.advance 6 8 t135978)
theorem t97140_ok : checkTreeNode 11 72 10 [5,1,0,2,9,0,3,7,8,4] [] [] t97140 = true := by
  dsimp only [t97140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135978_ok]
  decide +kernel
def t97139 : CertTree := (.conflictDup 1 4 8 10)
theorem t97139_ok : checkTreeNode 11 72 10 [5,1,9,2,0,0,3,7,8,4] [] [] t97139 = true := by
  decide +kernel
def t97138 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t97138_ok : checkTreeNode 11 72 10 [5,1,0,2,0,0,3,7,8,4] [9] [] t97138 = true := by
  decide +kernel
def t97137 : CertTree := (.conflictDup 6 8 8 10)
theorem t97137_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,3,9,8,4] [] [] t97137 = true := by
  decide +kernel
def t97136 : CertTree := (.dual 11 [(1,p 0x152907148308414420834618828c2)] [])
theorem t97136_ok : checkTreeNode 11 72 10 [5,1,0,2,9,7,3,0,8,4] [] [] t97136 = true := by
  decide +kernel
def t97135 : CertTree := (.conflictDup 1 4 8 10)
theorem t97135_ok : checkTreeNode 11 72 10 [5,1,9,2,0,7,3,0,8,4] [] [] t97135 = true := by
  decide +kernel
def t97134 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97134_ok : checkTreeNode 11 72 10 [5,1,0,2,0,7,3,0,8,4] [9] [] t97134 = true := by
  decide +kernel
def t83938 : CertTree := (.branch false t122609 [(2,t122610),(5,t122611),(8,t122612)])
theorem t83938_ok : checkTreeNode 11 72 10 [1,8,0,7,6,0,3,2,0,4] [] [] t83938 = true := by
  dsimp only [t83938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122609_ok,t122610_ok,t122611_ok,t122612_ok]
  decide +kernel
def t83937 : CertTree := (.dual 4 [(1,p 0x88c628b24318818c2)] [])
theorem t83937_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,3,2,9,4] [] [] t83937 = true := by
  decide +kernel
def t83936 : CertTree := (.dual 7 [(1,p 0x2a5250292712930d2c418820c2)] [])
theorem t83936_ok : checkTreeNode 11 72 10 [1,7,0,0,6,9,3,2,0,4] [] [] t83936 = true := by
  decide +kernel
def t83935 : CertTree := (.branch false t122605 [(2,t122606),(5,t122607),(8,t122608)])
theorem t83935_ok : checkTreeNode 11 72 10 [1,7,0,9,6,0,3,2,0,4] [] [] t83935 = true := by
  dsimp only [t83935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122605_ok,t122606_ok,t122607_ok,t122608_ok]
  decide +kernel
def t83934 : CertTree := (.branch false t122601 [(3,t122602),(5,t122603),(8,t122604)])
theorem t83934_ok : checkTreeNode 11 72 10 [1,7,9,0,6,0,3,2,0,4] [] [] t83934 = true := by
  dsimp only [t83934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122601_ok,t122602_ok,t122603_ok,t122604_ok]
  decide +kernel
def t83933 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83933_ok : checkTreeNode 11 72 10 [1,7,0,0,6,0,3,2,0,4] [9] [] t83933 = true := by
  decide +kernel
def t83932 : CertTree := (.branch false t122597 [(2,t122598),(5,t122599),(8,t122600)])
theorem t83932_ok : checkTreeNode 11 72 10 [1,8,0,6,7,0,3,2,0,4] [] [] t83932 = true := by
  dsimp only [t83932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122597_ok,t122598_ok,t122599_ok,t122600_ok]
  decide +kernel
def t83931 : CertTree := (.dual 4 [(1,p 0x89a294824318818c2)] [])
theorem t83931_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,3,2,9,4] [] [] t83931 = true := by
  decide +kernel
def t83930 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t83930_ok : checkTreeNode 11 72 10 [1,7,0,6,0,9,3,2,0,4] [] [] t83930 = true := by
  decide +kernel
def t83929 : CertTree := (.branch false t122593 [(2,t122594),(5,t122595),(8,t122596)])
theorem t83929_ok : checkTreeNode 11 72 10 [1,7,0,6,9,0,3,2,0,4] [] [] t83929 = true := by
  dsimp only [t83929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122593_ok,t122594_ok,t122595_ok,t122596_ok]
  decide +kernel
def t83928 : CertTree := (.branch false t122589 [(4,t122590),(5,t122591),(8,t122592)])
theorem t83928_ok : checkTreeNode 11 72 10 [1,7,9,6,0,0,3,2,0,4] [] [] t83928 = true := by
  dsimp only [t83928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122589_ok,t122590_ok,t122591_ok,t122592_ok]
  decide +kernel
def t83927 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83927_ok : checkTreeNode 11 72 10 [1,7,0,6,0,0,3,2,0,4] [9] [] t83927 = true := by
  decide +kernel
def t83926 : CertTree := (.dual 4 [(1,p 0x88c628b24318818c2)] [])
theorem t83926_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,3,2,9,4] [] [] t83926 = true := by
  decide +kernel
def t83925 : CertTree := (.dual 7 [(1,p 0x2a5250292712930d2c418820c2)] [])
theorem t83925_ok : checkTreeNode 11 72 10 [1,6,0,0,8,9,3,2,0,4] [] [] t83925 = true := by
  decide +kernel
def t83924 : CertTree := (.branch false t122585 [(2,t122586),(5,t122587),(8,t122588)])
theorem t83924_ok : checkTreeNode 11 72 10 [1,6,0,9,8,0,3,2,0,4] [] [] t83924 = true := by
  dsimp only [t83924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122585_ok,t122586_ok,t122587_ok,t122588_ok]
  decide +kernel
def t83923 : CertTree := (.branch false t122581 [(3,t122582),(5,t122583),(8,t122584)])
theorem t83923_ok : checkTreeNode 11 72 10 [1,6,9,0,8,0,3,2,0,4] [] [] t83923 = true := by
  dsimp only [t83923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122581_ok,t122582_ok,t122583_ok,t122584_ok]
  decide +kernel
def t83922 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t83922_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,3,2,0,4] [9] [] t83922 = true := by
  decide +kernel
def t83921 : CertTree := (.dual 4 [(1,p 0x89a294824318818c2)] [])
theorem t83921_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,3,2,9,4] [] [] t83921 = true := by
  decide +kernel
def t83920 : CertTree := (.dual 10003 [(952,p 0x54a4a0524e25262239482c418820c2),(477,p 0x54a4a0524e252622294824418820c2)] [])
theorem t83920_ok : checkTreeNode 11 72 10 [1,6,0,8,0,9,3,2,0,4] [] [] t83920 = true := by
  decide +kernel
def t83919 : CertTree := (.branch false t122577 [(2,t122578),(5,t122579),(8,t122580)])
theorem t83919_ok : checkTreeNode 11 72 10 [1,6,0,8,9,0,3,2,0,4] [] [] t83919 = true := by
  dsimp only [t83919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122577_ok,t122578_ok,t122579_ok,t122580_ok]
  decide +kernel
def t83918 : CertTree := (.branch false t122573 [(4,t122574),(5,t122575),(8,t122576)])
theorem t83918_ok : checkTreeNode 11 72 10 [1,6,9,8,0,0,3,2,0,4] [] [] t83918 = true := by
  dsimp only [t83918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122573_ok,t122574_ok,t122575_ok,t122576_ok]
  decide +kernel
def t83917 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t83917_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,3,2,0,4] [9] [] t83917 = true := by
  decide +kernel
def t59443 : CertTree := (.conflictDup 6 8 8 10)
theorem t59443_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,3,8,7,4] [] [] t59443 = true := by
  decide +kernel
def t59442 : CertTree := (.conflictDup 5 7 8 10)
theorem t59442_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,3,0,7,4] [] [] t59442 = true := by
  decide +kernel
def t59441 : CertTree := (.branch false t97142 [(2,t97143),(5,t97144),(7,t97145)])
theorem t59441_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,3,0,7,4] [] [] t59441 = true := by
  dsimp only [t59441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97142_ok,t97143_ok,t97144_ok,t97145_ok]
  decide +kernel
def t59440 : CertTree := (.conflictDup 1 4 8 10)
theorem t59440_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,3,0,7,4] [] [] t59440 = true := by
  decide +kernel
def t59439 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t59439_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,3,0,7,4] [8] [] t59439 = true := by
  decide +kernel
def t59438 : CertTree := (.branch false t97138 [(2,t97139),(4,t97140),(5,t97141)])
theorem t59438_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,3,7,8,4] [] [] t59438 = true := by
  dsimp only [t59438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97138_ok,t97139_ok,t97140_ok,t97141_ok]
  decide +kernel
def t59437 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t59437_ok : checkTreeNode 11 72 9 [5,1,0,2,0,8,3,7,0,4] [] [] t59437 = true := by
  decide +kernel
def t59436 : CertTree := (.conflictDup 3 5 6 8)
theorem t59436_ok : checkTreeNode 11 72 9 [5,1,0,2,8,0,3,7,0,4] [] [] t59436 = true := by
  decide +kernel
def t59435 : CertTree := (.conflictDup 2 4 6 8)
theorem t59435_ok : checkTreeNode 11 72 9 [5,1,8,2,0,0,3,7,0,4] [] [] t59435 = true := by
  decide +kernel
def t59434 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59434_ok : checkTreeNode 11 72 9 [5,1,0,2,0,0,3,7,0,4] [8] [] t59434 = true := by
  decide +kernel
def t59433 : CertTree := (.branch false t97134 [(2,t97135),(4,t97136),(7,t97137)])
theorem t59433_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,3,0,8,4] [] [] t59433 = true := by
  dsimp only [t59433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97134_ok,t97135_ok,t97136_ok,t97137_ok]
  decide +kernel
def t59432 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t59432_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,3,8,0,4] [] [] t59432 = true := by
  decide +kernel
def t59431 : CertTree := (.conflictDup 3 5 5 7)
theorem t59431_ok : checkTreeNode 11 72 9 [5,1,0,2,8,7,3,0,0,4] [] [] t59431 = true := by
  decide +kernel
def t59430 : CertTree := (.conflictDup 2 4 5 7)
theorem t59430_ok : checkTreeNode 11 72 9 [5,1,8,2,0,7,3,0,0,4] [] [] t59430 = true := by
  decide +kernel
def t59429 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59429_ok : checkTreeNode 11 72 9 [5,1,0,2,0,7,3,0,0,4] [8] [] t59429 = true := by
  decide +kernel
def t49895 : CertTree := (.conflictDup 3 5 6 9)
theorem t49895_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,3,2,8,4] [] [] t49895 = true := by
  decide +kernel
def t49894 : CertTree := (.conflictDup 3 5 5 8)
theorem t49894_ok : checkTreeNode 11 72 9 [1,0,0,7,6,8,3,2,0,4] [] [] t49894 = true := by
  decide +kernel
def t49893 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a18c4122082),(834,p 0x1529281493911cc5122082)] [])
theorem t49893_ok : checkTreeNode 11 72 9 [1,0,8,7,6,0,3,2,0,4] [] [] t49893 = true := by
  decide +kernel
def t49892 : CertTree := (.advance 0 2 t83938)
theorem t49892_ok : checkTreeNode 11 72 9 [1,8,0,7,6,0,3,2,0,4] [] [] t49892 = true := by
  dsimp only [t49892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83938_ok]
  decide +kernel
def t49891 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t49891_ok : checkTreeNode 11 72 9 [1,0,0,7,6,0,3,2,0,4] [8] [] t49891 = true := by
  decide +kernel
def t49890 : CertTree := (.branch false t83933 [(2,t83934),(3,t83935),(5,t83936),(8,t83937)])
theorem t49890_ok : checkTreeNode 11 72 9 [1,7,0,0,6,0,3,2,0,4] [] [] t49890 = true := by
  dsimp only [t49890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83933_ok,t83934_ok,t83935_ok,t83936_ok,t83937_ok]
  decide +kernel
def t49889 : CertTree := (.conflictDup 3 5 6 9)
theorem t49889_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,3,2,8,4] [] [] t49889 = true := by
  decide +kernel
def t49888 : CertTree := (.conflictDup 3 5 5 8)
theorem t49888_ok : checkTreeNode 11 72 9 [1,0,0,6,7,8,3,2,0,4] [] [] t49888 = true := by
  decide +kernel
def t49887 : CertTree := (.dual 10002 [(833,p 0x2a5250292722418a18c4122082),(834,p 0x1529281493911cc5122082)] [])
theorem t49887_ok : checkTreeNode 11 72 9 [1,0,8,6,7,0,3,2,0,4] [] [] t49887 = true := by
  decide +kernel
def t49886 : CertTree := (.advance 0 2 t83932)
theorem t49886_ok : checkTreeNode 11 72 9 [1,8,0,6,7,0,3,2,0,4] [] [] t49886 = true := by
  dsimp only [t49886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83932_ok]
  decide +kernel
def t49885 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t49885_ok : checkTreeNode 11 72 9 [1,0,0,6,7,0,3,2,0,4] [8] [] t49885 = true := by
  decide +kernel
def t49884 : CertTree := (.branch false t83927 [(2,t83928),(4,t83929),(5,t83930),(8,t83931)])
theorem t49884_ok : checkTreeNode 11 72 9 [1,7,0,6,0,0,3,2,0,4] [] [] t49884 = true := by
  dsimp only [t49884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83927_ok,t83928_ok,t83929_ok,t83930_ok,t83931_ok]
  decide +kernel
def t49883 : CertTree := (.dual 4 [(1,p 0x1134b24318818c2),(1,p 0x162108)] [])
theorem t49883_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,3,2,8,4] [] [] t49883 = true := by
  decide +kernel
def t49882 : CertTree := (.dual 6 [(1,p 0x54a4a0524e44d24418820c2)] [])
theorem t49882_ok : checkTreeNode 11 72 9 [1,6,0,0,0,8,3,2,0,4] [] [] t49882 = true := by
  decide +kernel
def t49881 : CertTree := (.branch false t83922 [(2,t83923),(3,t83924),(5,t83925),(8,t83926)])
theorem t49881_ok : checkTreeNode 11 72 9 [1,6,0,0,8,0,3,2,0,4] [] [] t49881 = true := by
  dsimp only [t49881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83922_ok,t83923_ok,t83924_ok,t83925_ok,t83926_ok]
  decide +kernel
def t49880 : CertTree := (.branch false t83917 [(2,t83918),(4,t83919),(5,t83920),(8,t83921)])
theorem t49880_ok : checkTreeNode 11 72 9 [1,6,0,8,0,0,3,2,0,4] [] [] t49880 = true := by
  dsimp only [t49880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83917_ok,t83918_ok,t83919_ok,t83920_ok,t83921_ok]
  decide +kernel
def t49879 : CertTree := (.dual 6 [(1,p 0xa94940a49c8a258a41842082102)] [])
theorem t49879_ok : checkTreeNode 11 72 9 [1,6,8,0,0,0,3,2,0,4] [] [] t49879 = true := by
  decide +kernel
def t49878 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t49878_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,3,2,0,4] [8] [] t49878 = true := by
  decide +kernel
def t30251 : CertTree := (.branch false t59439 [(2,t59440),(4,t59441),(5,t59442),(7,t59443)])
theorem t30251_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,3,0,7,4] [] [] t30251 = true := by
  dsimp only [t30251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59439_ok,t59440_ok,t59441_ok,t59442_ok,t59443_ok]
  decide +kernel
def t30250 : CertTree := (.branch false t59434 [(2,t59435),(4,t59436),(5,t59437),(8,t59438)])
theorem t30250_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,3,7,0,4] [] [] t30250 = true := by
  dsimp only [t30250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59434_ok,t59435_ok,t59436_ok,t59437_ok,t59438_ok]
  decide +kernel
def t30249 : CertTree := (.branch false t59429 [(2,t59430),(4,t59431),(7,t59432),(8,t59433)])
theorem t30249_ok : checkTreeNode 11 72 8 [5,1,0,2,0,7,3,0,0,4] [] [] t30249 = true := by
  dsimp only [t30249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59429_ok,t59430_ok,t59431_ok,t59432_ok,t59433_ok]
  decide +kernel
def t30248 : CertTree := (.dual 10000 [(741,p 0xaaa520e4c831441882c518828c2),(370,p 0xaaa520e44731439882c518828c2)] [])
theorem t30248_ok : checkTreeNode 11 72 8 [5,1,0,2,7,0,3,0,0,4] [] [] t30248 = true := by
  decide +kernel
def t30247 : CertTree := (.dual 5 [(1,p 0x154c841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t30247_ok : checkTreeNode 11 72 8 [5,1,7,2,0,0,3,0,0,4] [] [] t30247 = true := by
  decide +kernel
def t30246 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t30246_ok : checkTreeNode 11 72 8 [5,1,0,2,0,0,3,0,0,4] [7] [] t30246 = true := by
  decide +kernel
def t25483 : CertTree := (.dual 10001 [(1667,p 0x111cc51658e1882),(555,p 0xf18c51638a1082),(1111,p 0x1638a1082)] [])
theorem t25483_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,3,2,7,4] [] [] t25483 = true := by
  decide +kernel
def t25482 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t25482_ok : checkTreeNode 11 72 8 [1,0,0,0,6,7,3,2,0,4] [] [] t25482 = true := by
  decide +kernel
def t25481 : CertTree := (.branch false t49891 [(1,t49892),(2,t49893),(5,t49894),(8,t49895)])
theorem t25481_ok : checkTreeNode 11 72 8 [1,0,0,7,6,0,3,2,0,4] [] [] t25481 = true := by
  dsimp only [t25481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49891_ok,t49892_ok,t49893_ok,t49894_ok,t49895_ok]
  decide +kernel
def t25480 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483122082)] [])
theorem t25480_ok : checkTreeNode 11 72 8 [1,0,7,0,6,0,3,2,0,4] [] [] t25480 = true := by
  decide +kernel
def t25479 : CertTree := (.advance 0 2 t49890)
theorem t25479_ok : checkTreeNode 11 72 8 [1,7,0,0,6,0,3,2,0,4] [] [] t25479 = true := by
  dsimp only [t25479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49890_ok]
  decide +kernel
def t25478 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t25478_ok : checkTreeNode 11 72 8 [1,0,0,0,6,0,3,2,0,4] [7] [] t25478 = true := by
  decide +kernel
def t25477 : CertTree := (.dual 9999 [(769,p 0x133c62905922082),(769,p 0x1134529048a1082),(1539,p 0xd2c529048a1082)] [])
theorem t25477_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,3,2,7,4] [] [] t25477 = true := by
  decide +kernel
def t25476 : CertTree := (.dual 10002 [(313,p 0xa94940a49c524c4482907922082),(937,p 0xa94940a49c524c4472904922082),(1250,p 0x38a1082)] [])
theorem t25476_ok : checkTreeNode 11 72 8 [1,0,0,6,0,7,3,2,0,4] [] [] t25476 = true := by
  decide +kernel
def t25475 : CertTree := (.branch false t49885 [(1,t49886),(2,t49887),(5,t49888),(8,t49889)])
theorem t25475_ok : checkTreeNode 11 72 8 [1,0,0,6,7,0,3,2,0,4] [] [] t25475 = true := by
  dsimp only [t25475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49885_ok,t49886_ok,t49887_ok,t49888_ok,t49889_ok]
  decide +kernel
def t25474 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t25474_ok : checkTreeNode 11 72 8 [1,0,7,6,0,0,3,2,0,4] [] [] t25474 = true := by
  decide +kernel
def t25473 : CertTree := (.advance 0 2 t49884)
theorem t25473_ok : checkTreeNode 11 72 8 [1,7,0,6,0,0,3,2,0,4] [] [] t25473 = true := by
  dsimp only [t25473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49884_ok]
  decide +kernel
def t25472 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t25472_ok : checkTreeNode 11 72 8 [1,0,0,6,0,0,3,2,0,4] [7] [] t25472 = true := by
  decide +kernel
def t25471 : CertTree := (.branch false t49878 [(2,t49879),(3,t49880),(4,t49881),(5,t49882),(8,t49883)])
theorem t25471_ok : checkTreeNode 11 72 8 [1,6,0,0,0,0,3,2,0,4] [] [] t25471 = true := by
  dsimp only [t25471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49878_ok,t49879_ok,t49880_ok,t49881_ok,t49882_ok,t49883_ok]
  decide +kernel
def t12444 : CertTree := (.branch false t30246 [(2,t30247),(4,t30248),(5,t30249),(7,t30250),(8,t30251)])
theorem t12444_ok : checkTreeNode 11 72 7 [5,1,0,2,0,0,3,0,0,4] [] [] t12444 = true := by
  dsimp only [t12444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30246_ok,t30247_ok,t30248_ok,t30249_ok,t30250_ok,t30251_ok]
  decide +kernel
def t10337 : CertTree := (.dual 10000 [(833,p 0x2279658e1882),(834,p 0x1e69648e1882),(833,p 0x1e59648a1082),(833,p 0x1e59638a1082)] [])
theorem t10337_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,3,2,6,4] [] [] t10337 = true := by
  decide +kernel
def t10336 : CertTree := (.dual 5000 [(156,p 0x15292814938a49889e6962882),(469,p 0x15292814938a49889e4922082)] [])
theorem t10336_ok : checkTreeNode 11 72 7 [1,0,0,0,0,6,3,2,0,4] [] [] t10336 = true := by
  decide +kernel
def t10335 : CertTree := (.branch false t25478 [(1,t25479),(2,t25480),(3,t25481),(5,t25482),(8,t25483)])
theorem t10335_ok : checkTreeNode 11 72 7 [1,0,0,0,6,0,3,2,0,4] [] [] t10335 = true := by
  dsimp only [t10335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25478_ok,t25479_ok,t25480_ok,t25481_ok,t25482_ok,t25483_ok]
  decide +kernel
def t10334 : CertTree := (.branch false t25472 [(1,t25473),(2,t25474),(4,t25475),(5,t25476),(8,t25477)])
theorem t10334_ok : checkTreeNode 11 72 7 [1,0,0,6,0,0,3,2,0,4] [] [] t10334 = true := by
  dsimp only [t10334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25472_ok,t25473_ok,t25474_ok,t25475_ok,t25476_ok,t25477_ok]
  decide +kernel
def t10333 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t10333_ok : checkTreeNode 11 72 7 [1,0,6,0,0,0,3,2,0,4] [] [] t10333 = true := by
  decide +kernel
def t10332 : CertTree := (.advance 0 2 t25471)
theorem t10332_ok : checkTreeNode 11 72 7 [1,6,0,0,0,0,3,2,0,4] [] [] t10332 = true := by
  dsimp only [t10332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25471_ok]
  decide +kernel
def t10331 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e6962882),(2,p 0x2a525029272279a5922082),(2,p 0x1529281e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t10331_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,3,2,0,4] [6] [] t10331 = true := by
  decide +kernel
def t3887 : CertTree := (.dual 8 [(1,p 0xa9483933c729058a3109),(2,p 0x5)] [])
theorem t3887_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,3,0,5,4] [] [] t3887 = true := by
  decide +kernel
def t3886 : CertTree := (.dual 10001 [(253,p 0x15292814939544829058a3109),(380,p 0x15292814939344829058a3109),(633,p 0x1529281493913462905883109),(253,p 0x54a4a0524e34b14a4083185),(1266,p 0x3)] [])
theorem t3886_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,3,5,0,4] [] [] t3886 = true := by
  decide +kernel
def t3885 : CertTree := (.dual 9999 [(833,p 0x1554a41c520c3c729068c3109),(278,p 0x1554a41c520c3c72904883109),(1111,p 0x129485)] [])
theorem t3885_ok : checkTreeNode 11 72 6 [0,1,0,2,0,5,3,0,0,4] [] [] t3885 = true := by
  decide +kernel
def t3884 : CertTree := (.dual 10000 [(1111,p 0x1554a41c890628831058a310b),(1111,p 0x149483),(3334,p 0x3)] [])
theorem t3884_ok : checkTreeNode 11 72 6 [0,1,0,2,5,0,3,0,0,4] [] [] t3884 = true := by
  decide +kernel
def t3883 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394818a30a510b),(2,p 0xaaa520e44f18a40a5189),(2,p 0x1529081e68a5207),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t3883_ok : checkTreeNode 11 72 6 [0,1,5,2,0,0,3,0,0,4] [] [] t3883 = true := by
  decide +kernel
def t3882 : CertTree := (.advance 0 2 t12444)
theorem t3882_ok : checkTreeNode 11 72 6 [5,1,0,2,0,0,3,0,0,4] [] [] t3882 = true := by
  dsimp only [t3882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12444_ok]
  decide +kernel
def t3881 : CertTree := (.dual 30 [(1,p 0x2aa94839544729068a310b),(2,p 0x2aa9483913c62905883109),(2,p 0xa94840f3452903863107),(1,p 0xa4a468a5285),(9,p 0x3)] [])
theorem t3881_ok : checkTreeNode 11 72 6 [0,1,0,2,0,0,3,0,0,4] [5] [] t3881 = true := by
  decide +kernel
def t3255 : CertTree := (.branch false t10331 [(1,t10332),(2,t10333),(3,t10334),(4,t10335),(5,t10336),(8,t10337)])
theorem t3255_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,2,0,4] [] [] t3255 = true := by
  dsimp only [t3255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10331_ok,t10332_ok,t10333_ok,t10334_ok,t10335_ok,t10336_ok,t10337_ok]
  decide +kernel
def t872 : CertTree := (.branch false t3881 [(0,t3882),(2,t3883),(4,t3884),(5,t3885),(7,t3886),(8,t3887)])
theorem t872_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,3,0,0,4] [] [] t872 = true := by
  dsimp only [t872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3881_ok,t3882_ok,t3883_ok,t3884_ok,t3885_ok,t3886_ok,t3887_ok]
  decide +kernel
def t871 : CertTree := (.dual 9999 [(667,p 0x54a524a9483933c729058a3109),(666,p 0x54a524a9483913c72905883109),(4667,p 0x14a503)] [])
theorem t871_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,3,0,4,0] [] [] t871 = true := by
  decide +kernel
def t870 : CertTree := (.dual 10001 [(263,p 0x555292814939544729068a310b),(1053,p 0x55529281493913c62905883109),(789,p 0x54a4a468a5285),(2895,p 0x14a503)] [])
theorem t870_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,3,4,0,0] [] [] t870 = true := by
  decide +kernel
def t869 : CertTree := (.dual 9999 [(667,p 0x55554a41c4a0c3c729058a3109),(666,p 0x55554a41c420c3c72905883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t869_ok : checkTreeNode 11 72 5 [0,1,0,2,0,4,3,0,0,0] [] [] t869 = true := by
  decide +kernel
def t868 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t868_ok : checkTreeNode 11 72 5 [0,1,0,2,4,0,3,0,0,0] [] [] t868 = true := by
  decide +kernel
def t867 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394818a30a510b),(2,p 0x2aaaa520e44f18a40a5189),(2,p 0x55529081e68a5207),(1,p 0x54a4a468a5285),(9,p 0x14a503)] [])
theorem t867_ok : checkTreeNode 11 72 5 [0,1,4,2,0,0,3,0,0,0] [] [] t867 = true := by
  decide +kernel
def t866 : CertTree := (.dual 9999 [(667,p 0x55554a41c99e39482c518820c2),(666,p 0x55554a41c89e39482c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t866_ok : checkTreeNode 11 72 5 [4,1,0,2,0,0,3,0,0,0] [] [] t866 = true := by
  decide +kernel
def t865 : CertTree := (.dual 30 [(1,p 0xaaaa94839544729068a310b),(2,p 0xaaaa9483913c62905883109),(2,p 0x2aa94840f3452903863107),(1,p 0x54a4a468a5285),(9,p 0x14a503)] [])
theorem t865_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,3,0,0,0] [4] [] t865 = true := by
  decide +kernel
def t716 : CertTree := (.advance 6 8 t3255)
theorem t716_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,3,2,0,4] [] [] t716 = true := by
  dsimp only [t716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3255_ok]
  decide +kernel
def t715 : CertTree := (.dual 10001 [(833,p 0x54a524529029472279a5922082),(834,p 0x54a524529029472279658e1882),(833,p 0x2a529234b10840a1082),(1667,p 0x5294)] [])
theorem t715_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,3,2,4,0] [] [] t715 = true := by
  decide +kernel
def t714 : CertTree := (.dual 10000 [(227,p 0x555292814938a4988a26962882),(455,p 0x555292814938a4988a24922082),(227,p 0x555292814938a49889e4922082),(341,p 0x555292814938a49889a48e1882),(682,p 0x294a1238e1882)] [])
theorem t714_ok : checkTreeNode 11 72 5 [1,0,0,0,0,4,3,2,0,0] [] [] t714 = true := by
  decide +kernel
def t713 : CertTree := (.dual 10003 [(268,p 0x555292814939524c5225962882),(982,p 0x555292814939120c5165922082),(179,p 0x55529281493911cc51648e1882),(625,p 0x2a4a5210840a1082),(3392,p 0x5294)] [])
theorem t713_ok : checkTreeNode 11 72 5 [1,0,0,0,4,0,3,2,0,0] [] [] t713 = true := by
  decide +kernel
def t712 : CertTree := (.dual 10003 [(490,p 0x55529281493934472905922082),(883,p 0x55529281493913c62905922082),(98,p 0x55529281493912c529048e1882),(588,p 0x2a4a5214a50a1082),(98,p 0x1525290a1082),(3431,p 0x5294)] [])
theorem t712_ok : checkTreeNode 11 72 5 [1,0,0,4,0,0,3,2,0,0] [] [] t712 = true := by
  decide +kernel
def t711 : CertTree := (.dual 9998 [(247,p 0x555292814939344d1483162882),(185,p 0x555292814939344b1483162882),(617,p 0x555292814939344b1483122082),(247,p 0x555292814939144b1483122082),(185,p 0x55529281493913cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t711_ok : checkTreeNode 11 72 5 [1,0,4,0,0,0,3,2,0,0] [] [] t711 = true := by
  decide +kernel
def t710 : CertTree := (.conflictDup 0 2 6 8)
theorem t710_ok : checkTreeNode 11 72 5 [1,4,0,0,0,0,3,2,0,0] [] [] t710 = true := by
  decide +kernel
def t709 : CertTree := (.dual 30 [(1,p 0xaaa525029272a89e6962882),(2,p 0xaaa525029272279a5922082),(2,p 0x55529281e69638e1882),(1,p 0x2a525234b10840a1082),(9,p 0x5294)] [])
theorem t709_ok : checkTreeNode 11 72 5 [1,0,0,0,0,0,3,2,0,0] [4] [] t709 = true := by
  decide +kernel
def t136 : CertTree := (.branch false t865 [(0,t866),(2,t867),(4,t868),(5,t869),(7,t870),(8,t871),(9,t872)])
theorem t136_ok : checkTreeNode 11 72 4 [0,1,0,2,0,0,3,0,0,0] [] [] t136 = true := by
  dsimp only [t136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t865_ok,t866_ok,t867_ok,t868_ok,t869_ok,t870_ok,t871_ok,t872_ok]
  decide +kernel
def t134 : CertTree := (.dual 10002 [(370,p 0xaaaaaa990628831068c310d),(618,p 0xaaaaaa88e628731058a310b),(61,p 0x155533cd18c50c6205),(247,p 0x2aaa678c6305),(432,p 0x2aaa278c6305),(247,p 0xaaa88e7385),(62,p 0x2aa908405),(617,p 0x2a9908405),(679,p 0xa929485)] [])
theorem t134_ok : checkTreeNode 11 72 4 [0,1,0,2,3,0,0,0,0,0] [] [] t134 = true := by
  decide +kernel
def t133 : CertTree := (.dual 30 [(1,p 0xaaaaaaaa2394818a30a510b),(2,p 0x55555544f18a40a5189),(2,p 0x2aaaa79e68a5207),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t133_ok : checkTreeNode 11 72 4 [0,1,3,2,0,0,0,0,0,0] [] [] t133 = true := by
  decide +kernel
def t131 : CertTree := (.dual 30 [(1,p 0x1555555544729068a310b),(2,p 0x155555513c62905883109),(2,p 0x155553cf3452903863107),(1,p 0x1529291e68a5285),(9,p 0x14a503)] [])
theorem t131_ok : checkTreeNode 11 72 4 [0,1,0,2,0,0,0,0,0,0] [3] [] t131 = true := by
  decide +kernel
def t121 : CertTree := (.dual 8 [(1,p 0xaaaaa279a5922082),(1,p 0xaa279a69238a1082)] [])
theorem t121_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,0,0,2] [3] [] t121 = true := by
  decide +kernel
def t112 : CertTree := (.dual 30 [(1,p 0x1529492aaaa89e6962882),(2,p 0x1529492aaa279a5922082),(2,p 0x1529492a79e69638e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t112_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,0,0,2,0] [3] [] t112 = true := by
  decide +kernel
def t109 : CertTree := (.branch false t709 [(1,t710),(2,t711),(3,t712),(4,t713),(5,t714),(8,t715),(9,t716)])
theorem t109_ok : checkTreeNode 11 72 4 [1,0,0,0,0,0,3,2,0,0] [] [] t109 = true := by
  dsimp only [t109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t709_ok,t710_ok,t711_ok,t712_ok,t713_ok,t714_ok,t715_ok,t716_ok]
  decide +kernel
end Pure11L72
