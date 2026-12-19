import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226687 : CertTree := (.conflictDup 0 3 7 10)
theorem t226687_ok : checkTreeNode 11 72 16 [1,8,11,12,4,6,7,15,2,3] [14] [] t226687 = true := by
  decide +kernel
def t226686 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226686_ok : checkTreeNode 11 72 16 [1,8,11,12,4,6,7,0,2,3] [15,14] [] t226686 = true := by
  decide +kernel
def t226685 : CertTree := (.conflictDup 0 3 7 10)
theorem t226685_ok : checkTreeNode 11 72 16 [1,8,11,14,4,6,7,15,2,3] [12] [] t226685 = true := by
  decide +kernel
def t226684 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226684_ok : checkTreeNode 11 72 16 [1,8,11,14,4,6,7,0,2,3] [15,12] [] t226684 = true := by
  decide +kernel
def t226683 : CertTree := (.conflictDup 2 5 7 10)
theorem t226683_ok : checkTreeNode 11 72 16 [1,12,9,7,4,6,8,15,2,3] [] [] t226683 = true := by
  decide +kernel
def t226682 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226682_ok : checkTreeNode 11 72 16 [1,12,9,7,4,6,8,0,2,3] [15] [] t226682 = true := by
  decide +kernel
def t222266 : CertTree := (.conflictDup 1 3 7 10)
theorem t222266_ok : checkTreeNode 11 72 15 [1,8,11,12,4,6,7,14,2,3] [] [] t222266 = true := by
  decide +kernel
def t222265 : CertTree := (.branch false t226686 [(7,t226687)])
theorem t222265_ok : checkTreeNode 11 72 15 [1,8,11,12,4,6,7,0,2,3] [14] [] t222265 = true := by
  dsimp only [t222265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226686_ok,t226687_ok]
  decide +kernel
def t222264 : CertTree := (.conflictDup 1 3 7 10)
theorem t222264_ok : checkTreeNode 11 72 15 [1,8,11,0,4,6,7,14,2,3] [12] [] t222264 = true := by
  decide +kernel
def t222263 : CertTree := (.branch false t226684 [(7,t226685)])
theorem t222263_ok : checkTreeNode 11 72 15 [1,8,11,14,4,6,7,0,2,3] [12] [] t222263 = true := by
  dsimp only [t222263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226684_ok,t226685_ok]
  decide +kernel
def t222262 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t222262_ok : checkTreeNode 11 72 15 [1,8,11,0,4,6,7,0,2,3] [14,12] [] t222262 = true := by
  decide +kernel
def t222261 : CertTree := (.branch false t226682 [(7,t226683)])
theorem t222261_ok : checkTreeNode 11 72 15 [1,12,9,7,4,6,8,0,2,3] [] [] t222261 = true := by
  dsimp only [t222261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226682_ok,t226683_ok]
  decide +kernel
def t222260 : CertTree := (.conflictDup 0 5 6 10)
theorem t222260_ok : checkTreeNode 11 72 15 [1,8,12,7,4,6,14,13,2,3] [] [] t222260 = true := by
  decide +kernel
def t222259 : CertTree := (.dual 2 [(2,p 0x39ce)] [])
theorem t222259_ok : checkTreeNode 11 72 15 [1,8,12,7,4,6,0,13,2,3] [14] [] t222259 = true := by
  decide +kernel
def t211993 : CertTree := (.conflictDup 3 6 6 10)
theorem t211993_ok : checkTreeNode 11 72 14 [1,0,8,13,4,6,11,7,2,3] [] [] t211993 = true := by
  decide +kernel
def t211992 : CertTree := (.conflictDup 1 3 4 7)
theorem t211992_ok : checkTreeNode 11 72 14 [1,13,8,0,4,6,11,7,2,3] [] [] t211992 = true := by
  decide +kernel
def t211991 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t211991_ok : checkTreeNode 11 72 14 [1,0,8,0,4,6,11,7,2,3] [13] [] t211991 = true := by
  decide +kernel
def t211990 : CertTree := (.conflictDup 2 4 5 7)
theorem t211990_ok : checkTreeNode 11 72 14 [1,0,8,11,4,6,13,7,2,3] [] [] t211990 = true := by
  decide +kernel
def t211989 : CertTree := (.conflictDup 1 3 3 6)
theorem t211989_ok : checkTreeNode 11 72 14 [1,13,8,11,4,6,0,7,2,3] [] [] t211989 = true := by
  decide +kernel
def t211988 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t211988_ok : checkTreeNode 11 72 14 [1,0,8,11,4,6,0,7,2,3] [13] [] t211988 = true := by
  decide +kernel
def t211987 : CertTree := (.branch false t222265 [(7,t222266)])
theorem t211987_ok : checkTreeNode 11 72 14 [1,8,11,12,4,6,7,0,2,3] [] [] t211987 = true := by
  dsimp only [t211987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222265_ok,t222266_ok]
  decide +kernel
def t211986 : CertTree := (.branch false t222262 [(3,t222263),(7,t222264)])
theorem t211986_ok : checkTreeNode 11 72 14 [1,8,11,0,4,6,7,0,2,3] [12] [] t211986 = true := by
  dsimp only [t211986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222262_ok,t222263_ok,t222264_ok]
  decide +kernel
def t211985 : CertTree := (.advance 5 7 t222261)
theorem t211985_ok : checkTreeNode 11 72 14 [1,12,9,7,4,6,8,0,2,3] [] [] t211985 = true := by
  dsimp only [t211985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222261_ok]
  decide +kernel
def t211984 : CertTree := (.conflictDup 5 7 7 10)
theorem t211984_ok : checkTreeNode 11 72 14 [1,8,0,7,4,6,12,13,2,3] [] [] t211984 = true := by
  decide +kernel
def t211983 : CertTree := (.conflictDup 0 3 4 7)
theorem t211983_ok : checkTreeNode 11 72 14 [1,8,13,7,4,6,12,0,2,3] [] [] t211983 = true := by
  decide +kernel
def t211982 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t211982_ok : checkTreeNode 11 72 14 [1,8,0,7,4,6,12,0,2,3] [13] [] t211982 = true := by
  decide +kernel
def t211981 : CertTree := (.branch false t222259 [(6,t222260)])
theorem t211981_ok : checkTreeNode 11 72 14 [1,8,12,7,4,6,0,13,2,3] [] [] t211981 = true := by
  dsimp only [t211981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222259_ok,t222260_ok]
  decide +kernel
def t211980 : CertTree := (.conflictDup 2 4 5 7)
theorem t211980_ok : checkTreeNode 11 72 14 [1,8,12,7,4,6,13,0,2,3] [] [] t211980 = true := by
  decide +kernel
def t211979 : CertTree := (.dual 2 [(1,p 0x2639ce)] [])
theorem t211979_ok : checkTreeNode 11 72 14 [1,8,12,7,4,6,0,0,2,3] [13] [] t211979 = true := by
  decide +kernel
def t211978 : CertTree := (.conflictDup 2 5 5 7)
theorem t211978_ok : checkTreeNode 11 72 14 [1,0,7,8,4,6,13,9,2,3] [] [] t211978 = true := by
  decide +kernel
def t211977 : CertTree := (.conflictDup 0 2 7 10)
theorem t211977_ok : checkTreeNode 11 72 14 [1,13,7,8,4,6,0,9,2,3] [] [] t211977 = true := by
  decide +kernel
def t211976 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211976_ok : checkTreeNode 11 72 14 [1,0,7,8,4,6,0,9,2,3] [13] [] t211976 = true := by
  decide +kernel
def t211975 : CertTree := (.conflictDup 5 7 7 10)
theorem t211975_ok : checkTreeNode 11 72 14 [1,7,9,11,4,6,12,13,2,3] [] [] t211975 = true := by
  decide +kernel
def t211974 : CertTree := (.dual 3 [(1,p 0x5210)] [])
theorem t211974_ok : checkTreeNode 11 72 14 [1,7,9,11,4,6,12,0,2,3] [13] [] t211974 = true := by
  decide +kernel
def t191643 : CertTree := (.branch false t211991 [(1,t211992),(3,t211993)])
theorem t191643_ok : checkTreeNode 11 72 13 [1,0,8,0,4,6,11,7,2,3] [] [] t191643 = true := by
  dsimp only [t191643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211991_ok,t211992_ok,t211993_ok]
  decide +kernel
def t191642 : CertTree := (.branch false t211988 [(1,t211989),(6,t211990)])
theorem t191642_ok : checkTreeNode 11 72 13 [1,0,8,11,4,6,0,7,2,3] [] [] t191642 = true := by
  dsimp only [t191642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211988_ok,t211989_ok,t211990_ok]
  decide +kernel
def t191641 : CertTree := (.conflictDup 4 7 7 10)
theorem t191641_ok : checkTreeNode 11 72 13 [1,8,0,11,4,6,7,12,2,3] [] [] t191641 = true := by
  decide +kernel
def t191640 : CertTree := (.conflictDup 0 3 3 6)
theorem t191640_ok : checkTreeNode 11 72 13 [1,8,12,11,4,6,7,0,2,3] [] [] t191640 = true := by
  decide +kernel
def t191639 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t191639_ok : checkTreeNode 11 72 13 [1,8,0,11,4,6,7,0,2,3] [12] [] t191639 = true := by
  decide +kernel
def t191638 : CertTree := (.conflictDup 4 7 7 10)
theorem t191638_ok : checkTreeNode 11 72 13 [1,8,11,0,4,6,7,12,2,3] [] [] t191638 = true := by
  decide +kernel
def t191637 : CertTree := (.advance 5 7 t211987)
theorem t191637_ok : checkTreeNode 11 72 13 [1,8,11,12,4,6,7,0,2,3] [] [] t191637 = true := by
  dsimp only [t191637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211987_ok]
  decide +kernel
def t191636 : CertTree := (.advance 5 7 t211986)
theorem t191636_ok : checkTreeNode 11 72 13 [1,8,11,0,4,6,7,0,2,3] [12] [] t191636 = true := by
  dsimp only [t191636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211986_ok]
  decide +kernel
def t191635 : CertTree := (.conflictDup 3 6 7 10)
theorem t191635_ok : checkTreeNode 11 72 13 [1,0,9,7,4,6,8,12,2,3] [] [] t191635 = true := by
  decide +kernel
def t191634 : CertTree := (.advance 0 2 t211985)
theorem t191634_ok : checkTreeNode 11 72 13 [1,12,9,7,4,6,8,0,2,3] [] [] t191634 = true := by
  dsimp only [t191634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211985_ok]
  decide +kernel
def t191633 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t191633_ok : checkTreeNode 11 72 13 [1,0,9,7,4,6,8,0,2,3] [12] [] t191633 = true := by
  decide +kernel
def t191632 : CertTree := (.conflictDup 3 6 7 10)
theorem t191632_ok : checkTreeNode 11 72 13 [1,8,0,7,4,6,0,12,2,3] [] [] t191632 = true := by
  decide +kernel
def t191631 : CertTree := (.branch false t211982 [(2,t211983),(7,t211984)])
theorem t191631_ok : checkTreeNode 11 72 13 [1,8,0,7,4,6,12,0,2,3] [] [] t191631 = true := by
  dsimp only [t191631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211982_ok,t211983_ok,t211984_ok]
  decide +kernel
def t191630 : CertTree := (.branch false t211979 [(6,t211980),(7,t211981)])
theorem t191630_ok : checkTreeNode 11 72 13 [1,8,12,7,4,6,0,0,2,3] [] [] t191630 = true := by
  dsimp only [t191630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211979_ok,t211980_ok,t211981_ok]
  decide +kernel
def t191629 : CertTree := (.dual 2 [(1,p 0x4c739c18c6)] [])
theorem t191629_ok : checkTreeNode 11 72 13 [1,8,0,7,4,6,0,0,2,3] [12] [] t191629 = true := by
  decide +kernel
def t191628 : CertTree := (.branch false t211976 [(1,t211977),(6,t211978)])
theorem t191628_ok : checkTreeNode 11 72 13 [1,0,7,8,4,6,0,9,2,3] [] [] t191628 = true := by
  dsimp only [t191628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211976_ok,t211977_ok,t211978_ok]
  decide +kernel
def t191627 : CertTree := (.conflictDup 5 7 7 10)
theorem t191627_ok : checkTreeNode 11 72 13 [1,8,7,0,4,6,11,12,2,3] [] [] t191627 = true := by
  decide +kernel
def t191626 : CertTree := (.conflictDup 0 3 3 5)
theorem t191626_ok : checkTreeNode 11 72 13 [1,8,7,12,4,6,11,0,2,3] [] [] t191626 = true := by
  decide +kernel
def t191625 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t191625_ok : checkTreeNode 11 72 13 [1,8,7,0,4,6,11,0,2,3] [12] [] t191625 = true := by
  decide +kernel
def t191624 : CertTree := (.conflictDup 3 5 7 10)
theorem t191624_ok : checkTreeNode 11 72 13 [1,7,0,12,4,6,9,11,2,3] [] [] t191624 = true := by
  decide +kernel
def t191623 : CertTree := (.conflictDup 0 3 6 8)
theorem t191623_ok : checkTreeNode 11 72 13 [1,7,12,0,4,6,9,11,2,3] [] [] t191623 = true := by
  decide +kernel
def t191622 : CertTree := (.dual 5 [(1,p 0xd1c318818c2),(1,p 0x58e18c4)] [])
theorem t191622_ok : checkTreeNode 11 72 13 [1,7,0,0,4,6,9,11,2,3] [12] [] t191622 = true := by
  decide +kernel
def t191621 : CertTree := (.conflictDup 5 7 7 10)
theorem t191621_ok : checkTreeNode 11 72 13 [1,7,0,9,4,6,11,12,2,3] [] [] t191621 = true := by
  decide +kernel
def t191620 : CertTree := (.conflictDup 2 4 4 7)
theorem t191620_ok : checkTreeNode 11 72 13 [1,7,12,9,4,6,11,0,2,3] [] [] t191620 = true := by
  decide +kernel
def t191619 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t191619_ok : checkTreeNode 11 72 13 [1,7,0,9,4,6,11,0,2,3] [12] [] t191619 = true := by
  decide +kernel
def t191618 : CertTree := (.conflictDup 0 3 7 10)
theorem t191618_ok : checkTreeNode 11 72 13 [1,7,9,11,4,6,0,12,2,3] [] [] t191618 = true := by
  decide +kernel
def t191617 : CertTree := (.branch false t211974 [(7,t211975)])
theorem t191617_ok : checkTreeNode 11 72 13 [1,7,9,11,4,6,12,0,2,3] [] [] t191617 = true := by
  dsimp only [t191617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211974_ok,t211975_ok]
  decide +kernel
def t191616 : CertTree := (.dual 9999 [(3333,p 0xa9e39cc)] [])
theorem t191616_ok : checkTreeNode 11 72 13 [1,7,9,11,4,6,0,0,2,3] [12] [] t191616 = true := by
  decide +kernel
def t162234 : CertTree := (.advance 7 10 t191643)
theorem t162234_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,11,7,2,3] [] [] t162234 = true := by
  dsimp only [t162234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191643_ok]
  decide +kernel
def t162233 : CertTree := (.advance 7 10 t191642)
theorem t162233_ok : checkTreeNode 11 72 12 [1,0,8,11,4,6,0,7,2,3] [] [] t162233 = true := by
  dsimp only [t162233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191642_ok]
  decide +kernel
def t162232 : CertTree := (.conflictDup 0 2 7 10)
theorem t162232_ok : checkTreeNode 11 72 12 [1,11,8,0,4,6,0,7,2,3] [] [] t162232 = true := by
  decide +kernel
def t162231 : CertTree := (.dual 2 [(1,p 0x39ce10840a1082)] [])
theorem t162231_ok : checkTreeNode 11 72 12 [1,0,8,0,4,6,0,7,2,3] [11] [] t162231 = true := by
  decide +kernel
def t162230 : CertTree := (.conflictDup 5 7 7 9)
theorem t162230_ok : checkTreeNode 11 72 12 [1,8,0,0,4,6,7,11,2,3] [] [] t162230 = true := by
  decide +kernel
def t162229 : CertTree := (.branch false t191639 [(2,t191640),(7,t191641)])
theorem t162229_ok : checkTreeNode 11 72 12 [1,8,0,11,4,6,7,0,2,3] [] [] t162229 = true := by
  dsimp only [t162229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191639_ok,t191640_ok,t191641_ok]
  decide +kernel
def t162228 : CertTree := (.branch false t191636 [(3,t191637),(7,t191638)])
theorem t162228_ok : checkTreeNode 11 72 12 [1,8,11,0,4,6,7,0,2,3] [] [] t162228 = true := by
  dsimp only [t162228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191636_ok,t191637_ok,t191638_ok]
  decide +kernel
def t162227 : CertTree := (.dual 5 [(1,p 0x14840b1c318818c2),(1,p 0x25081618c6),(1,p 0x1218c6)] [])
theorem t162227_ok : checkTreeNode 11 72 12 [1,8,0,0,4,6,7,0,2,3] [11] [] t162227 = true := by
  decide +kernel
def t162226 : CertTree := (.branch false t191633 [(1,t191634),(7,t191635)])
theorem t162226_ok : checkTreeNode 11 72 12 [1,0,9,7,4,6,8,0,2,3] [] [] t162226 = true := by
  dsimp only [t162226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191633_ok,t191634_ok,t191635_ok]
  decide +kernel
def t162225 : CertTree := (.branch false t191629 [(2,t191630),(6,t191631),(7,t191632)])
theorem t162225_ok : checkTreeNode 11 72 12 [1,8,0,7,4,6,0,0,2,3] [] [] t162225 = true := by
  dsimp only [t162225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191629_ok,t191630_ok,t191631_ok,t191632_ok]
  decide +kernel
def t162224 : CertTree := (.conflictDup 2 4 7 10)
theorem t162224_ok : checkTreeNode 11 72 12 [1,0,7,9,4,6,8,11,2,3] [] [] t162224 = true := by
  decide +kernel
def t162223 : CertTree := (.conflictDup 1 3 4 7)
theorem t162223_ok : checkTreeNode 11 72 12 [1,11,7,9,4,6,8,0,2,3] [] [] t162223 = true := by
  decide +kernel
def t162222 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t162222_ok : checkTreeNode 11 72 12 [1,0,7,9,4,6,8,0,2,3] [11] [] t162222 = true := by
  decide +kernel
def t162221 : CertTree := (.advance 3 5 t191628)
theorem t162221_ok : checkTreeNode 11 72 12 [1,0,7,8,4,6,0,9,2,3] [] [] t162221 = true := by
  dsimp only [t162221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191628_ok]
  decide +kernel
def t162220 : CertTree := (.conflictDup 0 3 7 10)
theorem t162220_ok : checkTreeNode 11 72 12 [1,8,7,0,4,6,0,11,2,3] [] [] t162220 = true := by
  decide +kernel
def t162219 : CertTree := (.branch false t191625 [(3,t191626),(7,t191627)])
theorem t162219_ok : checkTreeNode 11 72 12 [1,8,7,0,4,6,11,0,2,3] [] [] t162219 = true := by
  dsimp only [t162219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191625_ok,t191626_ok,t191627_ok]
  decide +kernel
def t162218 : CertTree := (.conflictDup 1 3 3 5)
theorem t162218_ok : checkTreeNode 11 72 12 [1,8,7,11,4,6,0,0,2,3] [] [] t162218 = true := by
  decide +kernel
def t162217 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t162217_ok : checkTreeNode 11 72 12 [1,8,7,0,4,6,0,0,2,3] [11] [] t162217 = true := by
  decide +kernel
def t162216 : CertTree := (.branch false t191622 [(2,t191623),(3,t191624)])
theorem t162216_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,9,11,2,3] [] [] t162216 = true := by
  dsimp only [t162216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191622_ok,t191623_ok,t191624_ok]
  decide +kernel
def t162215 : CertTree := (.conflictDup 3 5 5 7)
theorem t162215_ok : checkTreeNode 11 72 12 [1,7,0,11,4,6,9,0,2,3] [] [] t162215 = true := by
  decide +kernel
def t162214 : CertTree := (.conflictDup 0 3 4 7)
theorem t162214_ok : checkTreeNode 11 72 12 [1,7,11,0,4,6,9,0,2,3] [] [] t162214 = true := by
  decide +kernel
def t162213 : CertTree := (.dual 5 [(1,p 0x14840b1c318818c2),(1,p 0x25081618c6),(1,p 0x1218c6)] [])
theorem t162213_ok : checkTreeNode 11 72 12 [1,7,0,0,4,6,9,0,2,3] [11] [] t162213 = true := by
  decide +kernel
def t162212 : CertTree := (.conflictDup 3 5 7 9)
theorem t162212_ok : checkTreeNode 11 72 12 [1,7,0,9,4,6,0,11,2,3] [] [] t162212 = true := by
  decide +kernel
def t162211 : CertTree := (.branch false t191619 [(2,t191620),(7,t191621)])
theorem t162211_ok : checkTreeNode 11 72 12 [1,7,0,9,4,6,11,0,2,3] [] [] t162211 = true := by
  dsimp only [t162211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191619_ok,t191620_ok,t191621_ok]
  decide +kernel
def t162210 : CertTree := (.conflictDup 0 3 3 6)
theorem t162210_ok : checkTreeNode 11 72 12 [1,7,11,9,4,6,0,0,2,3] [] [] t162210 = true := by
  decide +kernel
def t162209 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t162209_ok : checkTreeNode 11 72 12 [1,7,0,9,4,6,0,0,2,3] [11] [] t162209 = true := by
  decide +kernel
def t162208 : CertTree := (.conflictDup 1 3 7 10)
theorem t162208_ok : checkTreeNode 11 72 12 [1,7,9,0,4,6,0,11,2,3] [] [] t162208 = true := by
  decide +kernel
def t162207 : CertTree := (.conflictDup 0 3 5 7)
theorem t162207_ok : checkTreeNode 11 72 12 [1,7,9,0,4,6,11,0,2,3] [] [] t162207 = true := by
  decide +kernel
def t162206 : CertTree := (.branch false t191616 [(6,t191617),(7,t191618)])
theorem t162206_ok : checkTreeNode 11 72 12 [1,7,9,11,4,6,0,0,2,3] [] [] t162206 = true := by
  dsimp only [t162206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191616_ok,t191617_ok,t191618_ok]
  decide +kernel
def t162205 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t162205_ok : checkTreeNode 11 72 12 [1,7,9,0,4,6,0,0,2,3] [11] [] t162205 = true := by
  decide +kernel
def t125851 : CertTree := (.branch false t162231 [(1,t162232),(3,t162233),(6,t162234)])
theorem t125851_ok : checkTreeNode 11 72 11 [1,0,8,0,4,6,0,7,2,3] [] [] t125851 = true := by
  dsimp only [t125851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162231_ok,t162232_ok,t162233_ok,t162234_ok]
  decide +kernel
def t125850 : CertTree := (.branch false t162227 [(2,t162228),(3,t162229),(7,t162230)])
theorem t125850_ok : checkTreeNode 11 72 11 [1,8,0,0,4,6,7,0,2,3] [] [] t125850 = true := by
  dsimp only [t125850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162227_ok,t162228_ok,t162229_ok,t162230_ok]
  decide +kernel
def t125849 : CertTree := (.advance 3 5 t162226)
theorem t125849_ok : checkTreeNode 11 72 11 [1,0,9,7,4,6,8,0,2,3] [] [] t125849 = true := by
  dsimp only [t125849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162226_ok]
  decide +kernel
def t125848 : CertTree := (.advance 3 5 t162225)
theorem t125848_ok : checkTreeNode 11 72 11 [1,8,0,7,4,6,0,0,2,3] [] [] t125848 = true := by
  dsimp only [t125848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162225_ok]
  decide +kernel
def t125847 : CertTree := (.branch false t162222 [(1,t162223),(7,t162224)])
theorem t125847_ok : checkTreeNode 11 72 11 [1,0,7,9,4,6,8,0,2,3] [] [] t125847 = true := by
  dsimp only [t125847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162222_ok,t162223_ok,t162224_ok]
  decide +kernel
def t125846 : CertTree := (.advance 7 9 t162221)
theorem t125846_ok : checkTreeNode 11 72 11 [1,0,7,8,4,6,0,9,2,3] [] [] t125846 = true := by
  dsimp only [t125846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162221_ok]
  decide +kernel
def t125845 : CertTree := (.branch false t162217 [(3,t162218),(6,t162219),(7,t162220)])
theorem t125845_ok : checkTreeNode 11 72 11 [1,8,7,0,4,6,0,0,2,3] [] [] t125845 = true := by
  dsimp only [t125845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162217_ok,t162218_ok,t162219_ok,t162220_ok]
  decide +kernel
def t125844 : CertTree := (.branch false t162213 [(2,t162214),(3,t162215),(7,t162216)])
theorem t125844_ok : checkTreeNode 11 72 11 [1,7,0,0,4,6,9,0,2,3] [] [] t125844 = true := by
  dsimp only [t125844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162213_ok,t162214_ok,t162215_ok,t162216_ok]
  decide +kernel
def t125843 : CertTree := (.branch false t162209 [(2,t162210),(6,t162211),(7,t162212)])
theorem t125843_ok : checkTreeNode 11 72 11 [1,7,0,9,4,6,0,0,2,3] [] [] t125843 = true := by
  dsimp only [t125843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162209_ok,t162210_ok,t162211_ok,t162212_ok]
  decide +kernel
def t125842 : CertTree := (.branch false t162205 [(3,t162206),(6,t162207),(7,t162208)])
theorem t125842_ok : checkTreeNode 11 72 11 [1,7,9,0,4,6,0,0,2,3] [] [] t125842 = true := by
  dsimp only [t125842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162205_ok,t162206_ok,t162207_ok,t162208_ok]
  decide +kernel
def t86881 : CertTree := (.advance 4 6 t125851)
theorem t86881_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,0,7,2,3] [] [] t86881 = true := by
  dsimp only [t86881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125851_ok]
  decide +kernel
def t86880 : CertTree := (.conflictDup 3 6 6 9)
theorem t86880_ok : checkTreeNode 11 72 10 [1,0,0,8,4,6,7,9,2,3] [] [] t86880 = true := by
  decide +kernel
def t86879 : CertTree := (.conflictDup 2 4 4 7)
theorem t86879_ok : checkTreeNode 11 72 10 [1,0,9,8,4,6,7,0,2,3] [] [] t86879 = true := by
  decide +kernel
def t86878 : CertTree := (.conflictDup 0 2 4 6)
theorem t86878_ok : checkTreeNode 11 72 10 [1,9,0,8,4,6,7,0,2,3] [] [] t86878 = true := by
  decide +kernel
def t86877 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86877_ok : checkTreeNode 11 72 10 [1,0,0,8,4,6,7,0,2,3] [9] [] t86877 = true := by
  decide +kernel
def t86876 : CertTree := (.dual 8 [(2,p 0xb14830e1882)] [])
theorem t86876_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,7,9,2,3] [] [] t86876 = true := by
  decide +kernel
def t86875 : CertTree := (.conflictDup 3 5 5 7)
theorem t86875_ok : checkTreeNode 11 72 10 [1,0,8,9,4,6,7,0,2,3] [] [] t86875 = true := by
  decide +kernel
def t86874 : CertTree := (.conflictDup 1 3 4 7)
theorem t86874_ok : checkTreeNode 11 72 10 [1,9,8,0,4,6,7,0,2,3] [] [] t86874 = true := by
  decide +kernel
def t86873 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t86873_ok : checkTreeNode 11 72 10 [1,0,8,0,4,6,7,0,2,3] [9] [] t86873 = true := by
  decide +kernel
def t86872 : CertTree := (.advance 4 6 t125850)
theorem t86872_ok : checkTreeNode 11 72 10 [1,8,0,0,4,6,7,0,2,3] [] [] t86872 = true := by
  dsimp only [t86872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125850_ok]
  decide +kernel
def t86871 : CertTree := (.conflictDup 5 7 7 10)
theorem t86871_ok : checkTreeNode 11 72 10 [1,0,0,7,4,6,8,9,2,3] [] [] t86871 = true := by
  decide +kernel
def t86870 : CertTree := (.advance 4 6 t125849)
theorem t86870_ok : checkTreeNode 11 72 10 [1,0,9,7,4,6,8,0,2,3] [] [] t86870 = true := by
  dsimp only [t86870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125849_ok]
  decide +kernel
def t86869 : CertTree := (.conflictDup 0 2 4 6)
theorem t86869_ok : checkTreeNode 11 72 10 [1,9,0,7,4,6,8,0,2,3] [] [] t86869 = true := by
  decide +kernel
def t86868 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t86868_ok : checkTreeNode 11 72 10 [1,0,0,7,4,6,8,0,2,3] [9] [] t86868 = true := by
  decide +kernel
def t86867 : CertTree := (.conflictDup 3 5 7 9)
theorem t86867_ok : checkTreeNode 11 72 10 [1,0,8,7,4,6,0,9,2,3] [] [] t86867 = true := by
  decide +kernel
def t86866 : CertTree := (.conflictDup 2 4 5 7)
theorem t86866_ok : checkTreeNode 11 72 10 [1,0,8,7,4,6,9,0,2,3] [] [] t86866 = true := by
  decide +kernel
def t86865 : CertTree := (.conflictDup 0 2 4 6)
theorem t86865_ok : checkTreeNode 11 72 10 [1,9,8,7,4,6,0,0,2,3] [] [] t86865 = true := by
  decide +kernel
def t86864 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86864_ok : checkTreeNode 11 72 10 [1,0,8,7,4,6,0,0,2,3] [9] [] t86864 = true := by
  decide +kernel
def t86863 : CertTree := (.advance 4 6 t125848)
theorem t86863_ok : checkTreeNode 11 72 10 [1,8,0,7,4,6,0,0,2,3] [] [] t86863 = true := by
  dsimp only [t86863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125848_ok]
  decide +kernel
def t86862 : CertTree := (.conflictDup 5 7 7 10)
theorem t86862_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,8,9,2,3] [] [] t86862 = true := by
  decide +kernel
def t86861 : CertTree := (.advance 4 6 t125847)
theorem t86861_ok : checkTreeNode 11 72 10 [1,0,7,9,4,6,8,0,2,3] [] [] t86861 = true := by
  dsimp only [t86861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125847_ok]
  decide +kernel
def t86860 : CertTree := (.conflictDup 0 2 4 6)
theorem t86860_ok : checkTreeNode 11 72 10 [1,9,7,0,4,6,8,0,2,3] [] [] t86860 = true := by
  decide +kernel
def t86859 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(1667,p 0xa1082)] [])
theorem t86859_ok : checkTreeNode 11 72 10 [1,0,7,0,4,6,8,0,2,3] [9] [] t86859 = true := by
  decide +kernel
def t86858 : CertTree := (.advance 4 6 t125846)
theorem t86858_ok : checkTreeNode 11 72 10 [1,0,7,8,4,6,0,9,2,3] [] [] t86858 = true := by
  dsimp only [t86858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125846_ok]
  decide +kernel
def t86857 : CertTree := (.conflictDup 2 4 5 7)
theorem t86857_ok : checkTreeNode 11 72 10 [1,0,7,8,4,6,9,0,2,3] [] [] t86857 = true := by
  decide +kernel
def t86856 : CertTree := (.conflictDup 0 2 4 6)
theorem t86856_ok : checkTreeNode 11 72 10 [1,9,7,8,4,6,0,0,2,3] [] [] t86856 = true := by
  decide +kernel
def t86855 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86855_ok : checkTreeNode 11 72 10 [1,0,7,8,4,6,0,0,2,3] [9] [] t86855 = true := by
  decide +kernel
def t86854 : CertTree := (.advance 4 6 t125845)
theorem t86854_ok : checkTreeNode 11 72 10 [1,8,7,0,4,6,0,0,2,3] [] [] t86854 = true := by
  dsimp only [t86854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125845_ok]
  decide +kernel
def t86853 : CertTree := (.dual 1 [(1,p 0x1ce71218c6)] [])
theorem t86853_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,9,2,3] [] [] t86853 = true := by
  decide +kernel
def t86852 : CertTree := (.advance 4 6 t125844)
theorem t86852_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,9,0,2,3] [] [] t86852 = true := by
  dsimp only [t86852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125844_ok]
  decide +kernel
def t86851 : CertTree := (.advance 4 6 t125843)
theorem t86851_ok : checkTreeNode 11 72 10 [1,7,0,9,4,6,0,0,2,3] [] [] t86851 = true := by
  dsimp only [t86851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125843_ok]
  decide +kernel
def t86850 : CertTree := (.advance 4 6 t125842)
theorem t86850_ok : checkTreeNode 11 72 10 [1,7,9,0,4,6,0,0,2,3] [] [] t86850 = true := by
  dsimp only [t86850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125842_ok]
  decide +kernel
def t86849 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t86849_ok : checkTreeNode 11 72 10 [1,7,0,0,4,6,0,0,2,3] [9] [] t86849 = true := by
  decide +kernel
def t52186 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t52186_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,8,7,2,3] [] [] t52186 = true := by
  decide +kernel
def t52185 : CertTree := (.conflictDup 3 5 7 10)
theorem t52185_ok : checkTreeNode 11 72 9 [1,0,0,8,4,6,0,7,2,3] [] [] t52185 = true := by
  decide +kernel
def t52184 : CertTree := (.advance 7 9 t86881)
theorem t52184_ok : checkTreeNode 11 72 9 [1,0,8,0,4,6,0,7,2,3] [] [] t52184 = true := by
  dsimp only [t52184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86881_ok]
  decide +kernel
def t52183 : CertTree := (.conflictDup 0 2 7 9)
theorem t52183_ok : checkTreeNode 11 72 9 [1,8,0,0,4,6,0,7,2,3] [] [] t52183 = true := by
  decide +kernel
def t52182 : CertTree := (.dual 2 [(1,p 0x20e71238a1082),(1,p 0x1218c6)] [])
theorem t52182_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,0,7,2,3] [8] [] t52182 = true := by
  decide +kernel
def t52181 : CertTree := (.conflictDup 5 7 7 10)
theorem t52181_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,7,8,2,3] [] [] t52181 = true := by
  decide +kernel
def t52180 : CertTree := (.branch false t86877 [(1,t86878),(2,t86879),(7,t86880)])
theorem t52180_ok : checkTreeNode 11 72 9 [1,0,0,8,4,6,7,0,2,3] [] [] t52180 = true := by
  dsimp only [t52180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86877_ok,t86878_ok,t86879_ok,t86880_ok]
  decide +kernel
def t52179 : CertTree := (.branch false t86873 [(1,t86874),(3,t86875),(7,t86876)])
theorem t52179_ok : checkTreeNode 11 72 9 [1,0,8,0,4,6,7,0,2,3] [] [] t52179 = true := by
  dsimp only [t52179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86873_ok,t86874_ok,t86875_ok,t86876_ok]
  decide +kernel
def t52178 : CertTree := (.advance 0 2 t86872)
theorem t52178_ok : checkTreeNode 11 72 9 [1,8,0,0,4,6,7,0,2,3] [] [] t52178 = true := by
  dsimp only [t52178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86872_ok]
  decide +kernel
def t52177 : CertTree := (.dual 9998 [(833,p 0x54a41c520c29051e6922082),(2500,p 0x1238a1082)] [])
theorem t52177_ok : checkTreeNode 11 72 9 [1,0,0,0,4,6,7,0,2,3] [8] [] t52177 = true := by
  decide +kernel
def t52176 : CertTree := (.conflictDup 4 6 7 9)
theorem t52176_ok : checkTreeNode 11 72 9 [1,0,0,7,4,6,0,8,2,3] [] [] t52176 = true := by
  decide +kernel
def t52175 : CertTree := (.branch false t86868 [(1,t86869),(2,t86870),(7,t86871)])
theorem t52175_ok : checkTreeNode 11 72 9 [1,0,0,7,4,6,8,0,2,3] [] [] t52175 = true := by
  dsimp only [t52175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86868_ok,t86869_ok,t86870_ok,t86871_ok]
  decide +kernel
def t52174 : CertTree := (.branch false t86864 [(1,t86865),(6,t86866),(7,t86867)])
theorem t52174_ok : checkTreeNode 11 72 9 [1,0,8,7,4,6,0,0,2,3] [] [] t52174 = true := by
  dsimp only [t52174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86864_ok,t86865_ok,t86866_ok,t86867_ok]
  decide +kernel
def t52173 : CertTree := (.advance 0 2 t86863)
theorem t52173_ok : checkTreeNode 11 72 9 [1,8,0,7,4,6,0,0,2,3] [] [] t52173 = true := by
  dsimp only [t52173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86863_ok]
  decide +kernel
def t52172 : CertTree := (.dual 10000 [(417,p 0x55528e61072873906962882),(416,p 0x55524e60e72873906962882),(834,p 0x54739c48a1082),(833,p 0x1ce70a1082)] [])
theorem t52172_ok : checkTreeNode 11 72 9 [1,0,0,7,4,6,0,0,2,3] [8] [] t52172 = true := by
  decide +kernel
def t52171 : CertTree := (.conflictDup 4 6 7 9)
theorem t52171_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,8,2,3] [] [] t52171 = true := by
  decide +kernel
def t52170 : CertTree := (.branch false t86859 [(1,t86860),(3,t86861),(7,t86862)])
theorem t52170_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,8,0,2,3] [] [] t52170 = true := by
  dsimp only [t52170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86859_ok,t86860_ok,t86861_ok,t86862_ok]
  decide +kernel
def t52169 : CertTree := (.branch false t86855 [(1,t86856),(6,t86857),(7,t86858)])
theorem t52169_ok : checkTreeNode 11 72 9 [1,0,7,8,4,6,0,0,2,3] [] [] t52169 = true := by
  dsimp only [t52169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86855_ok,t86856_ok,t86857_ok,t86858_ok]
  decide +kernel
def t52168 : CertTree := (.advance 0 2 t86854)
theorem t52168_ok : checkTreeNode 11 72 9 [1,8,7,0,4,6,0,0,2,3] [] [] t52168 = true := by
  dsimp only [t52168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86854_ok]
  decide +kernel
def t52167 : CertTree := (.dual 8 [(1,p 0x5531ce60e728b14830e1882),(1,p 0x54f1ce60e728b14830e1882)] [])
theorem t52167_ok : checkTreeNode 11 72 9 [1,0,7,0,4,6,0,0,2,3] [8] [] t52167 = true := by
  decide +kernel
def t52166 : CertTree := (.branch false t86849 [(2,t86850),(3,t86851),(6,t86852),(7,t86853)])
theorem t52166_ok : checkTreeNode 11 72 9 [1,7,0,0,4,6,0,0,2,3] [] [] t52166 = true := by
  dsimp only [t52166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86849_ok,t86850_ok,t86851_ok,t86852_ok,t86853_ok]
  decide +kernel
def t26759 : CertTree := (.branch false t52182 [(1,t52183),(2,t52184),(3,t52185),(6,t52186)])
theorem t26759_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,7,2,3] [] [] t26759 = true := by
  dsimp only [t26759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52182_ok,t52183_ok,t52184_ok,t52185_ok,t52186_ok]
  decide +kernel
def t26758 : CertTree := (.branch false t52177 [(1,t52178),(2,t52179),(3,t52180),(7,t52181)])
theorem t26758_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,7,0,2,3] [] [] t26758 = true := by
  dsimp only [t26758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52177_ok,t52178_ok,t52179_ok,t52180_ok,t52181_ok]
  decide +kernel
def t26757 : CertTree := (.branch false t52172 [(1,t52173),(2,t52174),(6,t52175),(7,t52176)])
theorem t26757_ok : checkTreeNode 11 72 8 [1,0,0,7,4,6,0,0,2,3] [] [] t26757 = true := by
  dsimp only [t26757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52172_ok,t52173_ok,t52174_ok,t52175_ok,t52176_ok]
  decide +kernel
def t26756 : CertTree := (.branch false t52167 [(1,t52168),(3,t52169),(6,t52170),(7,t52171)])
theorem t26756_ok : checkTreeNode 11 72 8 [1,0,7,0,4,6,0,0,2,3] [] [] t26756 = true := by
  dsimp only [t26756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52167_ok,t52168_ok,t52169_ok,t52170_ok,t52171_ok]
  decide +kernel
def t26755 : CertTree := (.advance 0 2 t52166)
theorem t26755_ok : checkTreeNode 11 72 8 [1,7,0,0,4,6,0,0,2,3] [] [] t26755 = true := by
  dsimp only [t26755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52166_ok]
  decide +kernel
def t26754 : CertTree := (.dual 10000 [(769,p 0xaa639cc1ce51a58e1882),(385,p 0xaa639cc1ce51a48e1882),(769,p 0xa9e39cc1ce51a48e1882),(385,p 0xa9e39cc1ce51638e1882),(384,p 0x4cf1ce61638a1082)] [])
theorem t26754_ok : checkTreeNode 11 72 8 [1,0,0,0,4,6,0,0,2,3] [7] [] t26754 = true := by
  decide +kernel
def t11033 : CertTree := (.branch false t26754 [(1,t26755),(2,t26756),(3,t26757),(6,t26758),(7,t26759)])
theorem t11033_ok : checkTreeNode 11 72 7 [1,0,0,0,4,6,0,0,2,3] [] [] t11033 = true := by
  dsimp only [t11033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26754_ok,t26755_ok,t26756_ok,t26757_ok,t26758_ok,t26759_ok]
  decide +kernel
end Pure11L72
