import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211010 : CertTree := (.conflictDup 1 4 7 11)
theorem t211010_ok : checkTreeNode 12 85 18 [1,15,3,10,12,8,6,17,4,5,2] [] [] t211010 = true := by
  decide +kernel
def t211009 : CertTree := (.dual 48 [(2,p 0xb968389418420a),(1,p 0x5c941c420c),(2,p 0x5c841c420c),(3,p 0x22420e),(1,p 0x4210)] [])
theorem t211009_ok : checkTreeNode 12 85 18 [1,15,3,10,12,8,6,0,4,5,2] [17] [] t211009 = true := by
  decide +kernel
def t210539 : CertTree := (.branch false t211009 [(7,t211010)])
theorem t210539_ok : checkTreeNode 12 85 17 [1,15,3,10,12,8,6,0,4,5,2] [] [] t210539 = true := by
  dsimp only [t210539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211009_ok,t211010_ok]
  decide +kernel
def t209172 : CertTree := (.conflictDup 4 7 7 11)
theorem t209172_ok : checkTreeNode 12 85 16 [1,0,3,10,12,8,6,15,4,5,2] [] [] t209172 = true := by
  decide +kernel
def t209171 : CertTree := (.advance 0 2 t210539)
theorem t209171_ok : checkTreeNode 12 85 16 [1,15,3,10,12,8,6,0,4,5,2] [] [] t209171 = true := by
  dsimp only [t209171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210539_ok]
  decide +kernel
def t209170 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209170_ok : checkTreeNode 12 85 16 [1,0,3,10,12,8,6,0,4,5,2] [15] [] t209170 = true := by
  decide +kernel
def t209169 : CertTree := (.conflictDup 4 7 7 11)
theorem t209169_ok : checkTreeNode 12 85 16 [1,0,3,10,12,6,8,15,4,5,2] [] [] t209169 = true := by
  decide +kernel
def t209168 : CertTree := (.conflictDup 1 3 4 6)
theorem t209168_ok : checkTreeNode 12 85 16 [1,15,3,10,12,6,8,0,4,5,2] [] [] t209168 = true := by
  decide +kernel
def t209167 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t209167_ok : checkTreeNode 12 85 16 [1,0,3,10,12,6,8,0,4,5,2] [15] [] t209167 = true := by
  decide +kernel
def t204797 : CertTree := (.branch false t209170 [(1,t209171),(7,t209172)])
theorem t204797_ok : checkTreeNode 12 85 15 [1,0,3,10,12,8,6,0,4,5,2] [] [] t204797 = true := by
  dsimp only [t204797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209170_ok,t209171_ok,t209172_ok]
  decide +kernel
def t204796 : CertTree := (.branch false t209167 [(1,t209168),(7,t209169)])
theorem t204796_ok : checkTreeNode 12 85 15 [1,0,3,10,12,6,8,0,4,5,2] [] [] t204796 = true := by
  dsimp only [t204796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209167_ok,t209168_ok,t209169_ok]
  decide +kernel
def t193730 : CertTree := (.conflictDup 4 7 7 11)
theorem t193730_ok : checkTreeNode 12 85 14 [1,0,3,12,10,8,6,13,4,5,2] [] [] t193730 = true := by
  decide +kernel
def t193729 : CertTree := (.conflictDup 0 2 5 7)
theorem t193729_ok : checkTreeNode 12 85 14 [1,13,3,12,10,8,6,0,4,5,2] [] [] t193729 = true := by
  decide +kernel
def t193728 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t193728_ok : checkTreeNode 12 85 14 [1,0,3,12,10,8,6,0,4,5,2] [13] [] t193728 = true := by
  decide +kernel
def t193727 : CertTree := (.advance 5 7 t204797)
theorem t193727_ok : checkTreeNode 12 85 14 [1,0,3,10,12,8,6,0,4,5,2] [] [] t193727 = true := by
  dsimp only [t193727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204797_ok]
  decide +kernel
def t193726 : CertTree := (.conflictDup 4 7 7 11)
theorem t193726_ok : checkTreeNode 12 85 14 [1,0,3,12,8,10,6,13,4,5,2] [] [] t193726 = true := by
  decide +kernel
def t193725 : CertTree := (.conflictDup 1 3 5 7)
theorem t193725_ok : checkTreeNode 12 85 14 [1,13,3,12,8,10,6,0,4,5,2] [] [] t193725 = true := by
  decide +kernel
def t193724 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t193724_ok : checkTreeNode 12 85 14 [1,0,3,12,8,10,6,0,4,5,2] [13] [] t193724 = true := by
  decide +kernel
def t193723 : CertTree := (.conflictDup 4 7 7 11)
theorem t193723_ok : checkTreeNode 12 85 14 [1,0,3,12,10,6,8,13,4,5,2] [] [] t193723 = true := by
  decide +kernel
def t193722 : CertTree := (.conflictDup 0 2 5 7)
theorem t193722_ok : checkTreeNode 12 85 14 [1,13,3,12,10,6,8,0,4,5,2] [] [] t193722 = true := by
  decide +kernel
def t193721 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t193721_ok : checkTreeNode 12 85 14 [1,0,3,12,10,6,8,0,4,5,2] [13] [] t193721 = true := by
  decide +kernel
def t193720 : CertTree := (.advance 5 7 t204796)
theorem t193720_ok : checkTreeNode 12 85 14 [1,0,3,10,12,6,8,0,4,5,2] [] [] t193720 = true := by
  dsimp only [t193720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204796_ok]
  decide +kernel
def t193719 : CertTree := (.conflictDup 4 7 7 11)
theorem t193719_ok : checkTreeNode 12 85 14 [1,0,3,12,8,6,10,13,4,5,2] [] [] t193719 = true := by
  decide +kernel
def t193718 : CertTree := (.conflictDup 1 3 5 7)
theorem t193718_ok : checkTreeNode 12 85 14 [1,13,3,12,8,6,10,0,4,5,2] [] [] t193718 = true := by
  decide +kernel
def t193717 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t193717_ok : checkTreeNode 12 85 14 [1,0,3,12,8,6,10,0,4,5,2] [13] [] t193717 = true := by
  decide +kernel
def t171668 : CertTree := (.conflictDup 4 6 6 8)
theorem t171668_ok : checkTreeNode 12 85 13 [1,0,3,0,10,8,6,12,4,5,2] [] [] t171668 = true := by
  decide +kernel
def t171667 : CertTree := (.branch false t193728 [(1,t193729),(7,t193730)])
theorem t171667_ok : checkTreeNode 12 85 13 [1,0,3,12,10,8,6,0,4,5,2] [] [] t171667 = true := by
  dsimp only [t171667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193728_ok,t193729_ok,t193730_ok]
  decide +kernel
def t171666 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t171666_ok : checkTreeNode 12 85 13 [1,12,3,0,10,8,6,0,4,5,2] [] [] t171666 = true := by
  decide +kernel
def t171665 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171665_ok : checkTreeNode 12 85 13 [1,0,3,0,10,8,6,0,4,5,2] [12] [] t171665 = true := by
  decide +kernel
def t171664 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171664_ok : checkTreeNode 12 85 13 [1,0,3,10,0,8,6,12,4,5,2] [] [] t171664 = true := by
  decide +kernel
def t171663 : CertTree := (.advance 2 4 t193727)
theorem t171663_ok : checkTreeNode 12 85 13 [1,0,3,10,12,8,6,0,4,5,2] [] [] t171663 = true := by
  dsimp only [t171663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193727_ok]
  decide +kernel
def t171662 : CertTree := (.conflictDup 0 2 2 4)
theorem t171662_ok : checkTreeNode 12 85 13 [1,12,3,10,0,8,6,0,4,5,2] [] [] t171662 = true := by
  decide +kernel
def t171661 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171661_ok : checkTreeNode 12 85 13 [1,0,3,10,0,8,6,0,4,5,2] [12] [] t171661 = true := by
  decide +kernel
def t171660 : CertTree := (.conflictDup 5 7 7 9)
theorem t171660_ok : checkTreeNode 12 85 13 [1,0,3,0,8,10,6,12,4,5,2] [] [] t171660 = true := by
  decide +kernel
def t171659 : CertTree := (.branch false t193724 [(1,t193725),(7,t193726)])
theorem t171659_ok : checkTreeNode 12 85 13 [1,0,3,12,8,10,6,0,4,5,2] [] [] t171659 = true := by
  dsimp only [t171659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193724_ok,t193725_ok,t193726_ok]
  decide +kernel
def t171658 : CertTree := (.conflictDup 0 3 5 7)
theorem t171658_ok : checkTreeNode 12 85 13 [1,12,3,0,8,10,6,0,4,5,2] [] [] t171658 = true := by
  decide +kernel
def t171657 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171657_ok : checkTreeNode 12 85 13 [1,0,3,0,8,10,6,0,4,5,2] [12] [] t171657 = true := by
  decide +kernel
def t171656 : CertTree := (.conflictDup 2 5 7 10)
theorem t171656_ok : checkTreeNode 12 85 13 [1,0,3,10,8,0,6,12,4,5,2] [] [] t171656 = true := by
  decide +kernel
def t171655 : CertTree := (.conflictDup 3 5 5 7)
theorem t171655_ok : checkTreeNode 12 85 13 [1,0,3,10,8,12,6,0,4,5,2] [] [] t171655 = true := by
  decide +kernel
def t171654 : CertTree := (.conflictDup 0 2 2 4)
theorem t171654_ok : checkTreeNode 12 85 13 [1,12,3,10,8,0,6,0,4,5,2] [] [] t171654 = true := by
  decide +kernel
def t171653 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t171653_ok : checkTreeNode 12 85 13 [1,0,3,10,8,0,6,0,4,5,2] [12] [] t171653 = true := by
  decide +kernel
def t171652 : CertTree := (.conflictDup 4 6 7 9)
theorem t171652_ok : checkTreeNode 12 85 13 [1,0,3,0,10,6,8,12,4,5,2] [] [] t171652 = true := by
  decide +kernel
def t171651 : CertTree := (.branch false t193721 [(1,t193722),(7,t193723)])
theorem t171651_ok : checkTreeNode 12 85 13 [1,0,3,12,10,6,8,0,4,5,2] [] [] t171651 = true := by
  dsimp only [t171651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193721_ok,t193722_ok,t193723_ok]
  decide +kernel
def t171650 : CertTree := (.conflictDup 0 3 4 6)
theorem t171650_ok : checkTreeNode 12 85 13 [1,12,3,0,10,6,8,0,4,5,2] [] [] t171650 = true := by
  decide +kernel
def t171649 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171649_ok : checkTreeNode 12 85 13 [1,0,3,0,10,6,8,0,4,5,2] [12] [] t171649 = true := by
  decide +kernel
def t171648 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171648_ok : checkTreeNode 12 85 13 [1,0,3,10,0,6,8,12,4,5,2] [] [] t171648 = true := by
  decide +kernel
def t171647 : CertTree := (.advance 2 4 t193720)
theorem t171647_ok : checkTreeNode 12 85 13 [1,0,3,10,12,6,8,0,4,5,2] [] [] t171647 = true := by
  dsimp only [t171647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193720_ok]
  decide +kernel
def t171646 : CertTree := (.conflictDup 0 2 2 4)
theorem t171646_ok : checkTreeNode 12 85 13 [1,12,3,10,0,6,8,0,4,5,2] [] [] t171646 = true := by
  decide +kernel
def t171645 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171645_ok : checkTreeNode 12 85 13 [1,0,3,10,0,6,8,0,4,5,2] [12] [] t171645 = true := by
  decide +kernel
def t171644 : CertTree := (.conflictDup 5 7 7 9)
theorem t171644_ok : checkTreeNode 12 85 13 [1,0,3,0,8,6,10,12,4,5,2] [] [] t171644 = true := by
  decide +kernel
def t171643 : CertTree := (.branch false t193717 [(1,t193718),(7,t193719)])
theorem t171643_ok : checkTreeNode 12 85 13 [1,0,3,12,8,6,10,0,4,5,2] [] [] t171643 = true := by
  dsimp only [t171643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193717_ok,t193718_ok,t193719_ok]
  decide +kernel
def t171642 : CertTree := (.conflictDup 0 3 5 7)
theorem t171642_ok : checkTreeNode 12 85 13 [1,12,3,0,8,6,10,0,4,5,2] [] [] t171642 = true := by
  decide +kernel
def t171641 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171641_ok : checkTreeNode 12 85 13 [1,0,3,0,8,6,10,0,4,5,2] [12] [] t171641 = true := by
  decide +kernel
def t171640 : CertTree := (.conflictDup 4 6 7 9)
theorem t171640_ok : checkTreeNode 12 85 13 [1,0,3,0,6,10,8,12,4,5,2] [] [] t171640 = true := by
  decide +kernel
def t171639 : CertTree := (.conflictDup 3 5 5 7)
theorem t171639_ok : checkTreeNode 12 85 13 [1,0,3,12,6,10,8,0,4,5,2] [] [] t171639 = true := by
  decide +kernel
def t171638 : CertTree := (.conflictDup 0 3 4 6)
theorem t171638_ok : checkTreeNode 12 85 13 [1,12,3,0,6,10,8,0,4,5,2] [] [] t171638 = true := by
  decide +kernel
def t171637 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171637_ok : checkTreeNode 12 85 13 [1,0,3,0,6,10,8,0,4,5,2] [12] [] t171637 = true := by
  decide +kernel
def t171636 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t171636_ok : checkTreeNode 12 85 13 [1,0,3,0,6,8,10,12,4,5,2] [] [] t171636 = true := by
  decide +kernel
def t171635 : CertTree := (.conflictDup 3 5 5 7)
theorem t171635_ok : checkTreeNode 12 85 13 [1,0,3,12,6,8,10,0,4,5,2] [] [] t171635 = true := by
  decide +kernel
def t171634 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t171634_ok : checkTreeNode 12 85 13 [1,12,3,0,6,8,10,0,4,5,2] [] [] t171634 = true := by
  decide +kernel
def t171633 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t171633_ok : checkTreeNode 12 85 13 [1,0,3,0,6,8,10,0,4,5,2] [12] [] t171633 = true := by
  decide +kernel
def t171632 : CertTree := (.conflictDup 5 7 9 11)
theorem t171632_ok : checkTreeNode 12 85 13 [1,7,3,0,6,9,5,0,4,12,2] [] [] t171632 = true := by
  decide +kernel
def t171631 : CertTree := (.dual 8 [(1,p 0x5cb52458a41842082102),(1,p 0x172d49122106)] [])
theorem t171631_ok : checkTreeNode 12 85 13 [1,7,3,0,6,9,5,12,4,0,2] [] [] t171631 = true := by
  decide +kernel
def t171630 : CertTree := (.conflictDup 2 4 4 6)
theorem t171630_ok : checkTreeNode 12 85 13 [1,7,3,12,6,9,5,0,4,0,2] [] [] t171630 = true := by
  decide +kernel
def t171629 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171629_ok : checkTreeNode 12 85 13 [1,7,3,0,6,9,5,0,4,0,2] [12] [] t171629 = true := by
  decide +kernel
def t171628 : CertTree := (.conflictDup 5 7 8 10)
theorem t171628_ok : checkTreeNode 12 85 13 [1,6,3,0,8,11,5,0,4,12,2] [] [] t171628 = true := by
  decide +kernel
def t171627 : CertTree := (.conflictDup 5 7 7 9)
theorem t171627_ok : checkTreeNode 12 85 13 [1,6,3,0,8,11,5,12,4,0,2] [] [] t171627 = true := by
  decide +kernel
def t171626 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t171626_ok : checkTreeNode 12 85 13 [1,6,3,12,8,11,5,0,4,0,2] [] [] t171626 = true := by
  decide +kernel
def t171625 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t171625_ok : checkTreeNode 12 85 13 [1,6,3,0,8,11,5,0,4,0,2] [12] [] t171625 = true := by
  decide +kernel
def t136891 : CertTree := (.branch false t171665 [(1,t171666),(3,t171667),(7,t171668)])
theorem t136891_ok : checkTreeNode 12 85 12 [1,0,3,0,10,8,6,0,4,5,2] [] [] t136891 = true := by
  dsimp only [t136891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171665_ok,t171666_ok,t171667_ok,t171668_ok]
  decide +kernel
def t136890 : CertTree := (.branch false t171661 [(1,t171662),(4,t171663),(7,t171664)])
theorem t136890_ok : checkTreeNode 12 85 12 [1,0,3,10,0,8,6,0,4,5,2] [] [] t136890 = true := by
  dsimp only [t136890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171661_ok,t171662_ok,t171663_ok,t171664_ok]
  decide +kernel
def t136889 : CertTree := (.branch false t171657 [(1,t171658),(3,t171659),(7,t171660)])
theorem t136889_ok : checkTreeNode 12 85 12 [1,0,3,0,8,10,6,0,4,5,2] [] [] t136889 = true := by
  dsimp only [t136889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171657_ok,t171658_ok,t171659_ok,t171660_ok]
  decide +kernel
def t136888 : CertTree := (.branch false t171653 [(1,t171654),(5,t171655),(7,t171656)])
theorem t136888_ok : checkTreeNode 12 85 12 [1,0,3,10,8,0,6,0,4,5,2] [] [] t136888 = true := by
  dsimp only [t136888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171653_ok,t171654_ok,t171655_ok,t171656_ok]
  decide +kernel
def t136887 : CertTree := (.branch false t171649 [(1,t171650),(3,t171651),(7,t171652)])
theorem t136887_ok : checkTreeNode 12 85 12 [1,0,3,0,10,6,8,0,4,5,2] [] [] t136887 = true := by
  dsimp only [t136887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171649_ok,t171650_ok,t171651_ok,t171652_ok]
  decide +kernel
def t136886 : CertTree := (.branch false t171645 [(1,t171646),(4,t171647),(7,t171648)])
theorem t136886_ok : checkTreeNode 12 85 12 [1,0,3,10,0,6,8,0,4,5,2] [] [] t136886 = true := by
  dsimp only [t136886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171645_ok,t171646_ok,t171647_ok,t171648_ok]
  decide +kernel
def t136885 : CertTree := (.branch false t171641 [(1,t171642),(3,t171643),(7,t171644)])
theorem t136885_ok : checkTreeNode 12 85 12 [1,0,3,0,8,6,10,0,4,5,2] [] [] t136885 = true := by
  dsimp only [t136885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171641_ok,t171642_ok,t171643_ok,t171644_ok]
  decide +kernel
def t136884 : CertTree := (.branch false t171637 [(1,t171638),(3,t171639),(7,t171640)])
theorem t136884_ok : checkTreeNode 12 85 12 [1,0,3,0,6,10,8,0,4,5,2] [] [] t136884 = true := by
  dsimp only [t136884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171637_ok,t171638_ok,t171639_ok,t171640_ok]
  decide +kernel
def t136883 : CertTree := (.branch false t171633 [(1,t171634),(3,t171635),(7,t171636)])
theorem t136883_ok : checkTreeNode 12 85 12 [1,0,3,0,6,8,10,0,4,5,2] [] [] t136883 = true := by
  dsimp only [t136883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171633_ok,t171634_ok,t171635_ok,t171636_ok]
  decide +kernel
def t136882 : CertTree := (.conflictDup 4 7 7 10)
theorem t136882_ok : checkTreeNode 12 85 12 [1,0,3,0,7,9,5,11,4,6,2] [] [] t136882 = true := by
  decide +kernel
def t136881 : CertTree := (.conflictDup 2 4 5 7)
theorem t136881_ok : checkTreeNode 12 85 12 [1,0,3,11,7,9,5,0,4,6,2] [] [] t136881 = true := by
  decide +kernel
def t136880 : CertTree := (.conflictDup 0 2 8 11)
theorem t136880_ok : checkTreeNode 12 85 12 [1,11,3,0,7,9,5,0,4,6,2] [] [] t136880 = true := by
  decide +kernel
def t136879 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t136879_ok : checkTreeNode 12 85 12 [1,0,3,0,7,9,5,0,4,6,2] [11] [] t136879 = true := by
  decide +kernel
def t136878 : CertTree := (.branch false t171629 [(3,t171630),(7,t171631),(9,t171632)])
theorem t136878_ok : checkTreeNode 12 85 12 [1,7,3,0,6,9,5,0,4,0,2] [] [] t136878 = true := by
  dsimp only [t136878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171629_ok,t171630_ok,t171631_ok,t171632_ok]
  decide +kernel
def t136877 : CertTree := (.dual 10 [(1,p 0x264a0e3c731458a41842082102),(2,p 0x990838f18c5122106)] [])
theorem t136877_ok : checkTreeNode 12 85 12 [1,6,3,0,8,0,5,0,4,11,2] [] [] t136877 = true := by
  decide +kernel
def t136876 : CertTree := (.dual 8 [(1,p 0x2e5a9244731458a41842082102),(1,p 0xb96a48f18c5122106)] [])
theorem t136876_ok : checkTreeNode 12 85 12 [1,6,3,0,8,0,5,11,4,0,2] [] [] t136876 = true := by
  decide +kernel
def t136875 : CertTree := (.branch false t171625 [(3,t171626),(7,t171627),(9,t171628)])
theorem t136875_ok : checkTreeNode 12 85 12 [1,6,3,0,8,11,5,0,4,0,2] [] [] t136875 = true := by
  dsimp only [t136875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171625_ok,t171626_ok,t171627_ok,t171628_ok]
  decide +kernel
def t136874 : CertTree := (.dual 10001 [(241,p 0x2e5a925c941c88e62873103986),(964,p 0x172d492e4a0e4473143188),(60,p 0x172d492a4a0e4473143188),(181,p 0x172d4926420e4473143188),(120,p 0xb96a49121071e318a),(121,p 0x5a9444841c398c)] [])
theorem t136874_ok : checkTreeNode 12 85 12 [1,6,3,11,8,0,5,0,4,0,2] [] [] t136874 = true := by
  decide +kernel
def t136873 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t136873_ok : checkTreeNode 12 85 12 [1,6,3,0,8,0,5,0,4,0,2] [11] [] t136873 = true := by
  decide +kernel
def t98273 : CertTree := (.conflictDup 5 7 7 9)
theorem t98273_ok : checkTreeNode 12 85 11 [1,0,3,0,0,8,6,10,4,5,2] [] [] t98273 = true := by
  decide +kernel
def t98272 : CertTree := (.advance 8 11 t136891)
theorem t98272_ok : checkTreeNode 12 85 11 [1,0,3,0,10,8,6,0,4,5,2] [] [] t98272 = true := by
  dsimp only [t98272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136891_ok]
  decide +kernel
def t98271 : CertTree := (.advance 8 11 t136890)
theorem t98271_ok : checkTreeNode 12 85 11 [1,0,3,10,0,8,6,0,4,5,2] [] [] t98271 = true := by
  dsimp only [t98271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136890_ok]
  decide +kernel
def t98270 : CertTree := (.conflictDup 0 2 8 11)
theorem t98270_ok : checkTreeNode 12 85 11 [1,10,3,0,0,8,6,0,4,5,2] [] [] t98270 = true := by
  decide +kernel
def t98269 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t98269_ok : checkTreeNode 12 85 11 [1,0,3,0,0,8,6,0,4,5,2] [10] [] t98269 = true := by
  decide +kernel
def t98268 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t98268_ok : checkTreeNode 12 85 11 [1,0,3,0,8,0,6,10,4,5,2] [] [] t98268 = true := by
  decide +kernel
def t98267 : CertTree := (.advance 8 11 t136889)
theorem t98267_ok : checkTreeNode 12 85 11 [1,0,3,0,8,10,6,0,4,5,2] [] [] t98267 = true := by
  dsimp only [t98267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136889_ok]
  decide +kernel
def t98266 : CertTree := (.advance 8 11 t136888)
theorem t98266_ok : checkTreeNode 12 85 11 [1,0,3,10,8,0,6,0,4,5,2] [] [] t98266 = true := by
  dsimp only [t98266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136888_ok]
  decide +kernel
def t98265 : CertTree := (.conflictDup 0 2 8 11)
theorem t98265_ok : checkTreeNode 12 85 11 [1,10,3,0,8,0,6,0,4,5,2] [] [] t98265 = true := by
  decide +kernel
def t98264 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t98264_ok : checkTreeNode 12 85 11 [1,0,3,0,8,0,6,0,4,5,2] [10] [] t98264 = true := by
  decide +kernel
def t98263 : CertTree := (.conflictDup 5 7 7 9)
theorem t98263_ok : checkTreeNode 12 85 11 [1,0,3,0,0,6,8,10,4,5,2] [] [] t98263 = true := by
  decide +kernel
def t98262 : CertTree := (.advance 8 11 t136887)
theorem t98262_ok : checkTreeNode 12 85 11 [1,0,3,0,10,6,8,0,4,5,2] [] [] t98262 = true := by
  dsimp only [t98262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136887_ok]
  decide +kernel
def t98261 : CertTree := (.advance 8 11 t136886)
theorem t98261_ok : checkTreeNode 12 85 11 [1,0,3,10,0,6,8,0,4,5,2] [] [] t98261 = true := by
  dsimp only [t98261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136886_ok]
  decide +kernel
def t98260 : CertTree := (.conflictDup 0 2 8 11)
theorem t98260_ok : checkTreeNode 12 85 11 [1,10,3,0,0,6,8,0,4,5,2] [] [] t98260 = true := by
  decide +kernel
def t98259 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t98259_ok : checkTreeNode 12 85 11 [1,0,3,0,0,6,8,0,4,5,2] [10] [] t98259 = true := by
  decide +kernel
def t98258 : CertTree := (.conflictDup 4 6 7 9)
theorem t98258_ok : checkTreeNode 12 85 11 [1,0,3,0,8,6,0,10,4,5,2] [] [] t98258 = true := by
  decide +kernel
def t98257 : CertTree := (.advance 8 11 t136885)
theorem t98257_ok : checkTreeNode 12 85 11 [1,0,3,0,8,6,10,0,4,5,2] [] [] t98257 = true := by
  dsimp only [t98257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136885_ok]
  decide +kernel
def t98256 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t98256_ok : checkTreeNode 12 85 11 [1,0,3,10,8,6,0,0,4,5,2] [] [] t98256 = true := by
  decide +kernel
def t98255 : CertTree := (.conflictDup 0 2 8 11)
theorem t98255_ok : checkTreeNode 12 85 11 [1,10,3,0,8,6,0,0,4,5,2] [] [] t98255 = true := by
  decide +kernel
def t98254 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t98254_ok : checkTreeNode 12 85 11 [1,0,3,0,8,6,0,0,4,5,2] [10] [] t98254 = true := by
  decide +kernel
def t98253 : CertTree := (.dual 10000 [(234,p 0xb8e628f1883122082),(351,p 0x78e628d1483122082),(351,p 0x78e628d14830e1882),(204,p 0x78e628d10830e1882),(410,p 0x78c628b10830e1882),(146,p 0x78c628b10830a1082),(29,p 0x1e318a14840a1082),(1140,p 0x318c10840a1082)] [])
theorem t98253_ok : checkTreeNode 12 85 11 [1,0,3,0,6,0,8,10,4,5,2] [] [] t98253 = true := by
  decide +kernel
def t98252 : CertTree := (.advance 8 11 t136884)
theorem t98252_ok : checkTreeNode 12 85 11 [1,0,3,0,6,10,8,0,4,5,2] [] [] t98252 = true := by
  dsimp only [t98252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136884_ok]
  decide +kernel
def t98251 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x12840f18c50e1882)] [])
theorem t98251_ok : checkTreeNode 12 85 11 [1,0,3,10,6,0,8,0,4,5,2] [] [] t98251 = true := by
  decide +kernel
def t98250 : CertTree := (.conflictDup 0 2 8 11)
theorem t98250_ok : checkTreeNode 12 85 11 [1,10,3,0,6,0,8,0,4,5,2] [] [] t98250 = true := by
  decide +kernel
def t98249 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t98249_ok : checkTreeNode 12 85 11 [1,0,3,0,6,0,8,0,4,5,2] [10] [] t98249 = true := by
  decide +kernel
def t98248 : CertTree := (.conflictDup 4 6 7 9)
theorem t98248_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,0,10,4,5,2] [] [] t98248 = true := by
  decide +kernel
def t98247 : CertTree := (.advance 8 11 t136883)
theorem t98247_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,10,0,4,5,2] [] [] t98247 = true := by
  dsimp only [t98247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136883_ok]
  decide +kernel
def t98246 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t98246_ok : checkTreeNode 12 85 11 [1,0,3,10,6,8,0,0,4,5,2] [] [] t98246 = true := by
  decide +kernel
def t98245 : CertTree := (.conflictDup 0 2 8 11)
theorem t98245_ok : checkTreeNode 12 85 11 [1,10,3,0,6,8,0,0,4,5,2] [] [] t98245 = true := by
  decide +kernel
def t98244 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t98244_ok : checkTreeNode 12 85 11 [1,0,3,0,6,8,0,0,4,5,2] [10] [] t98244 = true := by
  decide +kernel
def t98243 : CertTree := (.branch false t136879 [(1,t136880),(3,t136881),(7,t136882)])
theorem t98243_ok : checkTreeNode 12 85 11 [1,0,3,0,7,9,5,0,4,6,2] [] [] t98243 = true := by
  dsimp only [t98243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136879_ok,t136880_ok,t136881_ok,t136882_ok]
  decide +kernel
def t98242 : CertTree := (.advance 0 3 t136878)
theorem t98242_ok : checkTreeNode 12 85 11 [1,7,3,0,6,9,5,0,4,0,2] [] [] t98242 = true := by
  dsimp only [t98242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136878_ok]
  decide +kernel
def t98241 : CertTree := (.branch false t136873 [(3,t136874),(5,t136875),(7,t136876),(9,t136877)])
theorem t98241_ok : checkTreeNode 12 85 11 [1,6,3,0,8,0,5,0,4,0,2] [] [] t98241 = true := by
  dsimp only [t98241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136873_ok,t136874_ok,t136875_ok,t136876_ok,t136877_ok]
  decide +kernel
def t60431 : CertTree := (.branch false t98269 [(1,t98270),(3,t98271),(4,t98272),(7,t98273)])
theorem t60431_ok : checkTreeNode 12 85 10 [1,0,3,0,0,8,6,0,4,5,2] [] [] t60431 = true := by
  dsimp only [t60431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98269_ok,t98270_ok,t98271_ok,t98272_ok,t98273_ok]
  decide +kernel
def t60430 : CertTree := (.branch false t98264 [(1,t98265),(3,t98266),(5,t98267),(7,t98268)])
theorem t60430_ok : checkTreeNode 12 85 10 [1,0,3,0,8,0,6,0,4,5,2] [] [] t60430 = true := by
  dsimp only [t60430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98264_ok,t98265_ok,t98266_ok,t98267_ok,t98268_ok]
  decide +kernel
def t60429 : CertTree := (.branch false t98259 [(1,t98260),(3,t98261),(4,t98262),(7,t98263)])
theorem t60429_ok : checkTreeNode 12 85 10 [1,0,3,0,0,6,8,0,4,5,2] [] [] t60429 = true := by
  dsimp only [t60429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98259_ok,t98260_ok,t98261_ok,t98262_ok,t98263_ok]
  decide +kernel
def t60428 : CertTree := (.branch false t98254 [(1,t98255),(3,t98256),(6,t98257),(7,t98258)])
theorem t60428_ok : checkTreeNode 12 85 10 [1,0,3,0,8,6,0,0,4,5,2] [] [] t60428 = true := by
  dsimp only [t60428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98254_ok,t98255_ok,t98256_ok,t98257_ok,t98258_ok]
  decide +kernel
def t60427 : CertTree := (.branch false t98249 [(1,t98250),(3,t98251),(5,t98252),(7,t98253)])
theorem t60427_ok : checkTreeNode 12 85 10 [1,0,3,0,6,0,8,0,4,5,2] [] [] t60427 = true := by
  dsimp only [t60427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98249_ok,t98250_ok,t98251_ok,t98252_ok,t98253_ok]
  decide +kernel
def t60426 : CertTree := (.branch false t98244 [(1,t98245),(3,t98246),(6,t98247),(7,t98248)])
theorem t60426_ok : checkTreeNode 12 85 10 [1,0,3,0,6,8,0,0,4,5,2] [] [] t60426 = true := by
  dsimp only [t60426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98244_ok,t98245_ok,t98246_ok,t98247_ok,t98248_ok]
  decide +kernel
def t60425 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t60425_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,9,4,6,2] [] [] t60425 = true := by
  decide +kernel
def t60424 : CertTree := (.advance 8 10 t98243)
theorem t60424_ok : checkTreeNode 12 85 10 [1,0,3,0,7,9,5,0,4,6,2] [] [] t60424 = true := by
  dsimp only [t60424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98243_ok]
  decide +kernel
def t60423 : CertTree := (.conflictDup 2 4 8 11)
theorem t60423_ok : checkTreeNode 12 85 10 [1,0,3,9,7,0,5,0,4,6,2] [] [] t60423 = true := by
  decide +kernel
def t60422 : CertTree := (.conflictDup 1 3 8 11)
theorem t60422_ok : checkTreeNode 12 85 10 [1,9,3,0,7,0,5,0,4,6,2] [] [] t60422 = true := by
  decide +kernel
def t60421 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t60421_ok : checkTreeNode 12 85 10 [1,0,3,0,7,0,5,0,4,6,2] [9] [] t60421 = true := by
  decide +kernel
def t60420 : CertTree := (.conflictDup 0 3 9 11)
theorem t60420_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,5,0,4,9,2] [] [] t60420 = true := by
  decide +kernel
def t60419 : CertTree := (.dual 10000 [(357,p 0xb96a48b5205a8e4c931468a41852082902),(714,p 0xb96a48b5205a8e4c831468a41852082902),(358,p 0x2e5a923c63142108)] [])
theorem t60419_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,5,9,4,0,2] [] [] t60419 = true := by
  decide +kernel
def t60418 : CertTree := (.advance 1 3 t98242)
theorem t60418_ok : checkTreeNode 12 85 10 [1,7,3,0,6,9,5,0,4,0,2] [] [] t60418 = true := by
  dsimp only [t60418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98242_ok]
  decide +kernel
def t60417 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t60417_ok : checkTreeNode 12 85 10 [1,7,3,9,6,0,5,0,4,0,2] [] [] t60417 = true := by
  decide +kernel
def t60416 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t60416_ok : checkTreeNode 12 85 10 [1,7,3,0,6,0,5,0,4,0,2] [9] [] t60416 = true := by
  decide +kernel
def t60415 : CertTree := (.advance 0 3 t98241)
theorem t60415_ok : checkTreeNode 12 85 10 [1,6,3,0,8,0,5,0,4,0,2] [] [] t60415 = true := by
  dsimp only [t60415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98241_ok]
  decide +kernel
def t32082 : CertTree := (.dual 48 [(2,p 0x1344f1883162882),(1,p 0x113cd1483122082),(2,p 0x113cd1083122082),(3,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t32082_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,6,8,4,5,2] [] [] t32082 = true := by
  decide +kernel
def t32081 : CertTree := (.advance 8 10 t60431)
theorem t32081_ok : checkTreeNode 12 85 9 [1,0,3,0,0,8,6,0,4,5,2] [] [] t32081 = true := by
  dsimp only [t32081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60431_ok]
  decide +kernel
def t32080 : CertTree := (.advance 8 10 t60430)
theorem t32080_ok : checkTreeNode 12 85 9 [1,0,3,0,8,0,6,0,4,5,2] [] [] t32080 = true := by
  dsimp only [t32080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60430_ok]
  decide +kernel
def t32079 : CertTree := (.conflictDup 2 4 8 11)
theorem t32079_ok : checkTreeNode 12 85 9 [1,0,3,8,0,0,6,0,4,5,2] [] [] t32079 = true := by
  decide +kernel
def t32078 : CertTree := (.conflictDup 1 3 8 11)
theorem t32078_ok : checkTreeNode 12 85 9 [1,8,3,0,0,0,6,0,4,5,2] [] [] t32078 = true := by
  decide +kernel
def t32077 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t32077_ok : checkTreeNode 12 85 9 [1,0,3,0,0,0,6,0,4,5,2] [8] [] t32077 = true := by
  decide +kernel
def t32076 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t32076_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,0,8,4,5,2] [] [] t32076 = true := by
  decide +kernel
def t32075 : CertTree := (.advance 8 10 t60429)
theorem t32075_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,8,0,4,5,2] [] [] t32075 = true := by
  dsimp only [t32075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60429_ok]
  decide +kernel
def t32074 : CertTree := (.advance 8 10 t60428)
theorem t32074_ok : checkTreeNode 12 85 9 [1,0,3,0,8,6,0,0,4,5,2] [] [] t32074 = true := by
  dsimp only [t32074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60428_ok]
  decide +kernel
def t32073 : CertTree := (.conflictDup 2 4 8 11)
theorem t32073_ok : checkTreeNode 12 85 9 [1,0,3,8,0,6,0,0,4,5,2] [] [] t32073 = true := by
  decide +kernel
def t32072 : CertTree := (.conflictDup 1 3 8 11)
theorem t32072_ok : checkTreeNode 12 85 9 [1,8,3,0,0,6,0,0,4,5,2] [] [] t32072 = true := by
  decide +kernel
def t32071 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t32071_ok : checkTreeNode 12 85 9 [1,0,3,0,0,6,0,0,4,5,2] [8] [] t32071 = true := by
  decide +kernel
def t32070 : CertTree := (.dual 4 [(1,p 0x2278e628b14830e1882)] [])
theorem t32070_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,0,8,4,5,2] [] [] t32070 = true := by
  decide +kernel
def t32069 : CertTree := (.advance 8 10 t60427)
theorem t32069_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,8,0,4,5,2] [] [] t32069 = true := by
  dsimp only [t32069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60427_ok]
  decide +kernel
def t32068 : CertTree := (.advance 8 10 t60426)
theorem t32068_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,0,0,4,5,2] [] [] t32068 = true := by
  dsimp only [t32068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60426_ok]
  decide +kernel
def t32067 : CertTree := (.conflictDup 2 4 8 11)
theorem t32067_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,0,0,4,5,2] [] [] t32067 = true := by
  decide +kernel
def t32066 : CertTree := (.conflictDup 1 3 8 11)
theorem t32066_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,0,0,4,5,2] [] [] t32066 = true := by
  decide +kernel
def t32065 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t32065_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,0,0,4,5,2] [8] [] t32065 = true := by
  decide +kernel
def t32064 : CertTree := (.branch false t60421 [(1,t60422),(3,t60423),(5,t60424),(7,t60425)])
theorem t32064_ok : checkTreeNode 12 85 9 [1,0,3,0,7,0,5,0,4,6,2] [] [] t32064 = true := by
  dsimp only [t32064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60421_ok,t60422_ok,t60423_ok,t60424_ok,t60425_ok]
  decide +kernel
def t32063 : CertTree := (.conflictDup 6 8 8 11)
theorem t32063_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,5,8,4,7,2] [] [] t32063 = true := by
  decide +kernel
def t32062 : CertTree := (.conflictDup 5 7 8 11)
theorem t32062_ok : checkTreeNode 12 85 9 [1,0,3,0,6,8,5,0,4,7,2] [] [] t32062 = true := by
  decide +kernel
def t32061 : CertTree := (.conflictDup 2 4 8 10)
theorem t32061_ok : checkTreeNode 12 85 9 [1,0,3,8,6,0,5,0,4,7,2] [] [] t32061 = true := by
  decide +kernel
def t32060 : CertTree := (.conflictDup 0 2 9 11)
theorem t32060_ok : checkTreeNode 12 85 9 [1,8,3,0,6,0,5,0,4,7,2] [] [] t32060 = true := by
  decide +kernel
def t32059 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t32059_ok : checkTreeNode 12 85 9 [1,0,3,0,6,0,5,0,4,7,2] [8] [] t32059 = true := by
  decide +kernel
def t32058 : CertTree := (.branch false t60416 [(3,t60417),(5,t60418),(7,t60419),(9,t60420)])
theorem t32058_ok : checkTreeNode 12 85 9 [1,7,3,0,6,0,5,0,4,0,2] [] [] t32058 = true := by
  dsimp only [t32058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60416_ok,t60417_ok,t60418_ok,t60419_ok,t60420_ok]
  decide +kernel
def t32057 : CertTree := (.conflictDup 0 3 9 11)
theorem t32057_ok : checkTreeNode 12 85 9 [1,6,3,0,0,0,5,0,4,8,2] [] [] t32057 = true := by
  decide +kernel
def t32056 : CertTree := (.dual 9998 [(588,p 0x172d4916a40a51c9a268a41852082902),(588,p 0xb96a48b52099e58a41842082102),(1177,p 0xb5286962108),(588,p 0x1a294a)] [])
theorem t32056_ok : checkTreeNode 12 85 9 [1,6,3,0,0,0,5,8,4,0,2] [] [] t32056 = true := by
  decide +kernel
def t32055 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(277,p 0x2e5a924c941c6922106),(556,p 0xb96a4884206922106),(1667,p 0x294a)] [])
theorem t32055_ok : checkTreeNode 12 85 9 [1,6,3,0,0,8,5,0,4,0,2] [] [] t32055 = true := by
  decide +kernel
def t32054 : CertTree := (.advance 1 3 t60415)
theorem t32054_ok : checkTreeNode 12 85 9 [1,6,3,0,8,0,5,0,4,0,2] [] [] t32054 = true := by
  dsimp only [t32054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60415_ok]
  decide +kernel
def t32053 : CertTree := (.dual 40 [(2,p 0x172d49264a0e44f18a40a51852882942),(7,p 0x2e5a924c941c79a2948),(1,p 0x2e5a9244841c79a2948)] [])
theorem t32053_ok : checkTreeNode 12 85 9 [1,6,3,8,0,0,5,0,4,0,2] [] [] t32053 = true := by
  decide +kernel
def t32052 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a278c41852082902),(1,p 0x2e5a925c941c89e68a41842082102),(2,p 0x2e5a925c841c89e68841842082102),(3,p 0x2e5a9244841c79a2908),(1,p 0x16a5084206962108)] [])
theorem t32052_ok : checkTreeNode 12 85 9 [1,6,3,0,0,0,5,0,4,0,2] [8] [] t32052 = true := by
  decide +kernel
def t16102 : CertTree := (.branch false t32077 [(1,t32078),(3,t32079),(4,t32080),(5,t32081),(7,t32082)])
theorem t16102_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,6,0,4,5,2] [] [] t16102 = true := by
  dsimp only [t16102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32077_ok,t32078_ok,t32079_ok,t32080_ok,t32081_ok,t32082_ok]
  decide +kernel
def t16101 : CertTree := (.branch false t32071 [(1,t32072),(3,t32073),(4,t32074),(6,t32075),(7,t32076)])
theorem t16101_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,0,0,4,5,2] [] [] t16101 = true := by
  dsimp only [t16101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32071_ok,t32072_ok,t32073_ok,t32074_ok,t32075_ok,t32076_ok]
  decide +kernel
def t16100 : CertTree := (.branch false t32065 [(1,t32066),(3,t32067),(5,t32068),(6,t32069),(7,t32070)])
theorem t16100_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,0,0,4,5,2] [] [] t16100 = true := by
  dsimp only [t16100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32065_ok,t32066_ok,t32067_ok,t32068_ok,t32069_ok,t32070_ok]
  decide +kernel
def t16099 : CertTree := (.conflictDup 6 8 8 11)
theorem t16099_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,7,4,6,2] [] [] t16099 = true := by
  decide +kernel
def t16098 : CertTree := (.conflictDup 5 7 8 11)
theorem t16098_ok : checkTreeNode 12 85 8 [1,0,3,0,0,7,5,0,4,6,2] [] [] t16098 = true := by
  decide +kernel
def t16097 : CertTree := (.advance 9 11 t32064)
theorem t16097_ok : checkTreeNode 12 85 8 [1,0,3,0,7,0,5,0,4,6,2] [] [] t16097 = true := by
  dsimp only [t16097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32064_ok]
  decide +kernel
def t16096 : CertTree := (.conflictDup 2 4 8 10)
theorem t16096_ok : checkTreeNode 12 85 8 [1,0,3,7,0,0,5,0,4,6,2] [] [] t16096 = true := by
  decide +kernel
def t16095 : CertTree := (.conflictDup 0 2 9 11)
theorem t16095_ok : checkTreeNode 12 85 8 [1,7,3,0,0,0,5,0,4,6,2] [] [] t16095 = true := by
  decide +kernel
def t16094 : CertTree := (.dual 48 [(2,p 0xb96839344f1883162882),(1,p 0xb9283913cd1483122082),(2,p 0xb9083913cd1083122082),(3,p 0x22420e3cd14840e1882),(1,p 0x421034b10840a1082)] [])
theorem t16094_ok : checkTreeNode 12 85 8 [1,0,3,0,0,0,5,0,4,6,2] [7] [] t16094 = true := by
  decide +kernel
def t16093 : CertTree := (.conflictDup 5 7 8 10)
theorem t16093_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,5,0,4,7,2] [] [] t16093 = true := by
  decide +kernel
def t16092 : CertTree := (.conflictDup 5 7 7 9)
theorem t16092_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,5,7,4,0,2] [] [] t16092 = true := by
  decide +kernel
def t16091 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16091_ok : checkTreeNode 12 85 8 [1,0,3,0,7,6,5,0,4,0,2] [] [] t16091 = true := by
  decide +kernel
def t16090 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t16090_ok : checkTreeNode 12 85 8 [1,0,3,7,0,6,5,0,4,0,2] [] [] t16090 = true := by
  decide +kernel
def t16089 : CertTree := (.conflictDup 0 3 5 7)
theorem t16089_ok : checkTreeNode 12 85 8 [1,7,3,0,0,6,5,0,4,0,2] [] [] t16089 = true := by
  decide +kernel
def t16088 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t16088_ok : checkTreeNode 12 85 8 [1,0,3,0,0,6,5,0,4,0,2] [7] [] t16088 = true := by
  decide +kernel
def t16087 : CertTree := (.branch false t32059 [(1,t32060),(3,t32061),(5,t32062),(7,t32063)])
theorem t16087_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,5,0,4,7,2] [] [] t16087 = true := by
  dsimp only [t16087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32059_ok,t32060_ok,t32061_ok,t32062_ok,t32063_ok]
  decide +kernel
def t16086 : CertTree := (.dual 10001 [(577,p 0x172d4916a40b51c990628f1883162882),(240,p 0x172d4916a40b51c990628b1483162882),(193,p 0x172d4916a40b51c990628b14830e1882),(240,p 0x172d4916a40b51c88e628b14830e1882)] [])
theorem t16086_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,5,7,4,0,2] [] [] t16086 = true := by
  decide +kernel
def t16085 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t16085_ok : checkTreeNode 12 85 8 [1,0,3,0,6,7,5,0,4,0,2] [] [] t16085 = true := by
  decide +kernel
def t16084 : CertTree := (.dual 10001 [(455,p 0x172d492e5a0e4c8314398818c3162882),(454,p 0xb96a497250722398a18c4122082),(909,p 0x5cb524890838f18c50e1882)] [])
theorem t16084_ok : checkTreeNode 12 85 8 [1,0,3,7,6,0,5,0,4,0,2] [] [] t16084 = true := by
  decide +kernel
def t16083 : CertTree := (.advance 0 2 t32058)
theorem t16083_ok : checkTreeNode 12 85 8 [1,7,3,0,6,0,5,0,4,0,2] [] [] t16083 = true := by
  dsimp only [t16083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32058_ok]
  decide +kernel
def t16082 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f1883162882),(1,p 0x2e5a925c941c88e628d1483122082),(2,p 0x2e5a925c841c88e628d1083122082),(3,p 0xb96a49121071e318a14840e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t16082_ok : checkTreeNode 12 85 8 [1,0,3,0,6,0,5,0,4,0,2] [7] [] t16082 = true := by
  decide +kernel
def t16081 : CertTree := (.branch false t32052 [(3,t32053),(4,t32054),(5,t32055),(7,t32056),(9,t32057)])
theorem t16081_ok : checkTreeNode 12 85 8 [1,6,3,0,0,0,5,0,4,0,2] [] [] t16081 = true := by
  dsimp only [t16081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32052_ok,t32053_ok,t32054_ok,t32055_ok,t32056_ok,t32057_ok]
  decide +kernel
def t7432 : CertTree := (.dual 10001 [(263,p 0x5d344f1883162882),(790,p 0x4d13cd1483122082),(789,p 0x113cd14840e1882)] [])
theorem t7432_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,6,4,5,2] [] [] t7432 = true := by
  decide +kernel
def t7431 : CertTree := (.advance 9 11 t16102)
theorem t7431_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,6,0,4,5,2] [] [] t7431 = true := by
  dsimp only [t7431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16102_ok]
  decide +kernel
def t7430 : CertTree := (.advance 9 11 t16101)
theorem t7430_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,0,0,4,5,2] [] [] t7430 = true := by
  dsimp only [t7430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16101_ok]
  decide +kernel
def t7429 : CertTree := (.advance 9 11 t16100)
theorem t7429_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,0,0,4,5,2] [] [] t7429 = true := by
  dsimp only [t7429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16100_ok]
  decide +kernel
def t7428 : CertTree := (.conflictDup 2 4 8 10)
theorem t7428_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,0,0,4,5,2] [] [] t7428 = true := by
  decide +kernel
def t7427 : CertTree := (.conflictDup 0 2 9 11)
theorem t7427_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,0,0,4,5,2] [] [] t7427 = true := by
  decide +kernel
def t7426 : CertTree := (.dual 48 [(2,p 0x175d344f1883162882),(1,p 0x174d13cd1483122082),(2,p 0x174513cd1083122082),(3,p 0x4513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t7426_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,0,0,4,5,2] [6] [] t7426 = true := by
  decide +kernel
def t7425 : CertTree := (.branch false t16094 [(1,t16095),(3,t16096),(4,t16097),(5,t16098),(7,t16099)])
theorem t7425_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,0,4,6,2] [] [] t7425 = true := by
  dsimp only [t7425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16094_ok,t16095_ok,t16096_ok,t16097_ok,t16098_ok,t16099_ok]
  decide +kernel
def t7424 : CertTree := (.dual 9998 [(526,p 0x2e5a922d4816a39344f1883162882),(181,p 0x2e5a922d4816a39344b1483162882),(115,p 0x2e5a922d4816a39344b1483122082),(181,p 0x2e5a922d4816a39144b1483122082),(148,p 0x16a5112c910830e1882),(148,p 0x5a9444b10840e1882),(543,p 0x5a9434b10840a1082),(148,p 0x16a50d14a50a1082)] [])
theorem t7424_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,6,4,0,2] [] [] t7424 = true := by
  decide +kernel
def t7423 : CertTree := (.branch false t16088 [(1,t16089),(3,t16090),(4,t16091),(7,t16092),(9,t16093)])
theorem t7423_ok : checkTreeNode 12 85 7 [1,0,3,0,0,6,5,0,4,0,2] [] [] t7423 = true := by
  dsimp only [t7423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16088_ok,t16089_ok,t16090_ok,t16091_ok,t16092_ok,t16093_ok]
  decide +kernel
def t7422 : CertTree := (.branch false t16082 [(1,t16083),(3,t16084),(5,t16085),(7,t16086),(9,t16087)])
theorem t7422_ok : checkTreeNode 12 85 7 [1,0,3,0,6,0,5,0,4,0,2] [] [] t7422 = true := by
  dsimp only [t7422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16082_ok,t16083_ok,t16084_ok,t16085_ok,t16086_ok,t16087_ok]
  decide +kernel
def t7421 : CertTree := (.dual 10000 [(655,p 0x2e5a925cb41c99e39481ca3162882),(178,p 0x2e5a925cb41c99e394818a3122082),(298,p 0x172d49264a0e3cd14a4122082),(476,p 0x172d4910840f14a50e1882)] [])
theorem t7421_ok : checkTreeNode 12 85 7 [1,0,3,6,0,0,5,0,4,0,2] [] [] t7421 = true := by
  decide +kernel
def t7420 : CertTree := (.advance 0 2 t16081)
theorem t7420_ok : checkTreeNode 12 85 7 [1,6,3,0,0,0,5,0,4,0,2] [] [] t7420 = true := by
  dsimp only [t7420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16081_ok]
  decide +kernel
def t7419 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f1883162882),(1,p 0x5cb524b9283913cd1483122082),(2,p 0x5cb524b9083913cd1083122082),(3,p 0x172d4922420e3cd14840e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t7419_ok : checkTreeNode 12 85 7 [1,0,3,0,0,0,5,0,4,0,2] [6] [] t7419 = true := by
  decide +kernel
def t2889 : CertTree := (.conflictDup 0 2 9 11)
theorem t2889_ok : checkTreeNode 12 85 6 [1,5,3,0,0,0,0,0,0,4,2] [] [] t2889 = true := by
  decide +kernel
def t2888 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t2888_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,0,4,2] [5] [] t2888 = true := by
  decide +kernel
def t2887 : CertTree := (.branch false t7426 [(1,t7427),(3,t7428),(4,t7429),(5,t7430),(6,t7431),(7,t7432)])
theorem t2887_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,0,4,5,2] [] [] t2887 = true := by
  dsimp only [t2887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7426_ok,t7427_ok,t7428_ok,t7429_ok,t7430_ok,t7431_ok,t7432_ok]
  decide +kernel
def t2886 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d34cd1883162882),(334,p 0x5cb5245a904d33cd1483122082),(500,p 0x5cb5245a904d13cd1483122082),(166,p 0x5cb5245a904cf34b10830e1882),(334,p 0xb96a48f34d10840e1882),(166,p 0xd14a50a1082)] [])
theorem t2886_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,0,5,4,0,2] [] [] t2886 = true := by
  decide +kernel
def t2885 : CertTree := (.branch false t7419 [(1,t7420),(3,t7421),(4,t7422),(5,t7423),(7,t7424),(9,t7425)])
theorem t2885_ok : checkTreeNode 12 85 6 [1,0,3,0,0,0,5,0,4,0,2] [] [] t2885 = true := by
  dsimp only [t2885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7419_ok,t7420_ok,t7421_ok,t7422_ok,t7423_ok,t7424_ok,t7425_ok]
  decide +kernel
end Pure12L85
