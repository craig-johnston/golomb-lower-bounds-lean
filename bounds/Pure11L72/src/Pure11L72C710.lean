import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229982 : CertTree := (.conflictDup 1 3 6 10)
theorem t229982_ok : checkTreeNode 11 72 18 [1,4,17,7,9,11,3,10,2,6] [] [] t229982 = true := by
  decide +kernel
def t229981 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229981_ok : checkTreeNode 11 72 18 [1,4,0,7,9,11,3,10,2,6] [17] [] t229981 = true := by
  decide +kernel
def t228925 : CertTree := (.branch false t229981 [(2,t229982)])
theorem t228925_ok : checkTreeNode 11 72 17 [1,4,0,7,9,11,3,10,2,6] [] [] t228925 = true := by
  dsimp only [t228925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229981_ok,t229982_ok]
  decide +kernel
def t226621 : CertTree := (.conflictDup 3 5 7 10)
theorem t226621_ok : checkTreeNode 11 72 16 [1,4,9,11,12,7,3,15,2,6] [] [] t226621 = true := by
  decide +kernel
def t226620 : CertTree := (.dual 11 [(1,p 0x54a41c4a0c),(3,p 0x4210)] [])
theorem t226620_ok : checkTreeNode 11 72 16 [1,4,9,11,12,7,3,0,2,6] [15] [] t226620 = true := by
  decide +kernel
def t226619 : CertTree := (.advance 3 5 t228925)
theorem t226619_ok : checkTreeNode 11 72 16 [1,4,0,7,9,11,3,10,2,6] [] [] t226619 = true := by
  dsimp only [t226619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228925_ok]
  decide +kernel
def t226618 : CertTree := (.conflictDup 3 5 7 10)
theorem t226618_ok : checkTreeNode 11 72 16 [1,4,7,14,9,10,3,15,2,6] [] [] t226618 = true := by
  decide +kernel
def t226617 : CertTree := (.dual 1 [] [])
theorem t226617_ok : checkTreeNode 11 72 16 [1,4,7,14,9,10,3,0,2,6] [15] [] t226617 = true := by
  decide +kernel
def t226616 : CertTree := (.conflictDup 3 5 7 10)
theorem t226616_ok : checkTreeNode 11 72 16 [1,4,7,9,14,10,3,15,2,6] [] [] t226616 = true := by
  decide +kernel
def t226615 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t226615_ok : checkTreeNode 11 72 16 [1,4,7,9,14,10,3,0,2,6] [15] [] t226615 = true := by
  decide +kernel
def t222116 : CertTree := (.branch false t226620 [(7,t226621)])
theorem t222116_ok : checkTreeNode 11 72 15 [1,4,9,11,12,7,3,0,2,6] [] [] t222116 = true := by
  dsimp only [t222116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226620_ok,t226621_ok]
  decide +kernel
def t222115 : CertTree := (.advance 6 9 t226619)
theorem t222115_ok : checkTreeNode 11 72 15 [1,4,0,7,9,11,3,10,2,6] [] [] t222115 = true := by
  dsimp only [t222115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226619_ok]
  decide +kernel
def t222114 : CertTree := (.conflictDup 4 7 7 10)
theorem t222114_ok : checkTreeNode 11 72 15 [1,4,7,0,9,10,3,14,2,6] [] [] t222114 = true := by
  decide +kernel
def t222113 : CertTree := (.branch false t226617 [(7,t226618)])
theorem t222113_ok : checkTreeNode 11 72 15 [1,4,7,14,9,10,3,0,2,6] [] [] t222113 = true := by
  dsimp only [t222113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226617_ok,t226618_ok]
  decide +kernel
def t222112 : CertTree := (.dual 2 [(1,p 0x44841c2108)] [])
theorem t222112_ok : checkTreeNode 11 72 15 [1,4,7,0,9,10,3,0,2,6] [14] [] t222112 = true := by
  decide +kernel
def t222111 : CertTree := (.conflictDup 2 4 7 9)
theorem t222111_ok : checkTreeNode 11 72 15 [1,4,7,9,0,10,3,14,2,6] [] [] t222111 = true := by
  decide +kernel
def t222110 : CertTree := (.branch false t226615 [(7,t226616)])
theorem t222110_ok : checkTreeNode 11 72 15 [1,4,7,9,14,10,3,0,2,6] [] [] t222110 = true := by
  dsimp only [t222110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226615_ok,t226616_ok]
  decide +kernel
def t222109 : CertTree := (.dual 4 [(1,p 0x264a0e)] [])
theorem t222109_ok : checkTreeNode 11 72 15 [1,4,7,9,0,10,3,0,2,6] [14] [] t222109 = true := by
  decide +kernel
def t211766 : CertTree := (.conflictDup 3 5 5 7)
theorem t211766_ok : checkTreeNode 11 72 14 [1,0,4,6,13,11,8,7,2,3] [] [] t211766 = true := by
  decide +kernel
def t211765 : CertTree := (.conflictDup 1 3 6 9)
theorem t211765_ok : checkTreeNode 11 72 14 [1,13,4,6,0,11,8,7,2,3] [] [] t211765 = true := by
  decide +kernel
def t211764 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t211764_ok : checkTreeNode 11 72 14 [1,0,4,6,0,11,8,7,2,3] [13] [] t211764 = true := by
  decide +kernel
def t211763 : CertTree := (.conflictDup 2 5 6 10)
theorem t211763_ok : checkTreeNode 11 72 14 [1,0,4,6,13,8,11,7,2,3] [] [] t211763 = true := by
  decide +kernel
def t211762 : CertTree := (.conflictDup 1 4 6 10)
theorem t211762_ok : checkTreeNode 11 72 14 [1,13,4,6,0,8,11,7,2,3] [] [] t211762 = true := by
  decide +kernel
def t211761 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t211761_ok : checkTreeNode 11 72 14 [1,0,4,6,0,8,11,7,2,3] [13] [] t211761 = true := by
  decide +kernel
def t211760 : CertTree := (.conflictDup 3 6 6 10)
theorem t211760_ok : checkTreeNode 11 72 14 [1,0,4,6,11,8,13,7,2,3] [] [] t211760 = true := by
  decide +kernel
def t211759 : CertTree := (.conflictDup 1 3 3 5)
theorem t211759_ok : checkTreeNode 11 72 14 [1,13,4,6,11,8,0,7,2,3] [] [] t211759 = true := by
  decide +kernel
def t211758 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211758_ok : checkTreeNode 11 72 14 [1,0,4,6,11,8,0,7,2,3] [13] [] t211758 = true := by
  decide +kernel
def t211757 : CertTree := (.conflictDup 3 6 6 10)
theorem t211757_ok : checkTreeNode 11 72 14 [1,0,4,6,8,11,13,7,2,3] [] [] t211757 = true := by
  decide +kernel
def t211756 : CertTree := (.conflictDup 0 2 3 5)
theorem t211756_ok : checkTreeNode 11 72 14 [1,13,4,6,8,11,0,7,2,3] [] [] t211756 = true := by
  decide +kernel
def t211755 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t211755_ok : checkTreeNode 11 72 14 [1,0,4,6,8,11,0,7,2,3] [13] [] t211755 = true := by
  decide +kernel
def t211641 : CertTree := (.conflictDup 3 5 7 10)
theorem t211641_ok : checkTreeNode 11 72 14 [1,4,11,9,12,7,3,13,2,6] [] [] t211641 = true := by
  decide +kernel
def t211640 : CertTree := (.dual 10 [(1,p 0x54a41c520c),(1,p 0x4210)] [])
theorem t211640_ok : checkTreeNode 11 72 14 [1,4,11,9,12,7,3,0,2,6] [13] [] t211640 = true := by
  decide +kernel
def t211639 : CertTree := (.advance 0 3 t222116)
theorem t211639_ok : checkTreeNode 11 72 14 [1,4,9,11,12,7,3,0,2,6] [] [] t211639 = true := by
  dsimp only [t211639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222116_ok]
  decide +kernel
def t211638 : CertTree := (.conflictDup 2 4 7 10)
theorem t211638_ok : checkTreeNode 11 72 14 [1,4,10,11,7,9,3,13,2,6] [] [] t211638 = true := by
  decide +kernel
def t211637 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c)] [])
theorem t211637_ok : checkTreeNode 11 72 14 [1,4,10,11,7,9,3,0,2,6] [13] [] t211637 = true := by
  decide +kernel
def t211636 : CertTree := (.conflictDup 1 4 7 10)
theorem t211636_ok : checkTreeNode 11 72 14 [1,4,10,7,11,9,3,13,2,6] [] [] t211636 = true := by
  decide +kernel
def t211635 : CertTree := (.dual 6 [(1,p 0x2a520e)] [])
theorem t211635_ok : checkTreeNode 11 72 14 [1,4,10,7,11,9,3,0,2,6] [13] [] t211635 = true := by
  decide +kernel
def t211634 : CertTree := (.advance 5 7 t222115)
theorem t211634_ok : checkTreeNode 11 72 14 [1,4,0,7,9,11,3,10,2,6] [] [] t211634 = true := by
  dsimp only [t211634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222115_ok]
  decide +kernel
def t211633 : CertTree := (.branch false t222112 [(3,t222113),(7,t222114)])
theorem t211633_ok : checkTreeNode 11 72 14 [1,4,7,0,9,10,3,0,2,6] [] [] t211633 = true := by
  dsimp only [t211633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222112_ok,t222113_ok,t222114_ok]
  decide +kernel
def t211632 : CertTree := (.conflictDup 1 4 7 10)
theorem t211632_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,3,13,2,6] [] [] t211632 = true := by
  decide +kernel
def t211631 : CertTree := (.conflictDup 0 4 4 6)
theorem t211631_ok : checkTreeNode 11 72 14 [1,4,7,10,9,13,3,0,2,6] [] [] t211631 = true := by
  decide +kernel
def t211630 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t211630_ok : checkTreeNode 11 72 14 [1,4,7,10,9,0,3,0,2,6] [13] [] t211630 = true := by
  decide +kernel
def t211629 : CertTree := (.branch false t222109 [(4,t222110),(7,t222111)])
theorem t211629_ok : checkTreeNode 11 72 14 [1,4,7,9,0,10,3,0,2,6] [] [] t211629 = true := by
  dsimp only [t211629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222109_ok,t222110_ok,t222111_ok]
  decide +kernel
def t211628 : CertTree := (.conflictDup 0 4 7 10)
theorem t211628_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,3,13,2,6] [] [] t211628 = true := by
  decide +kernel
def t211627 : CertTree := (.conflictDup 2 4 5 7)
theorem t211627_ok : checkTreeNode 11 72 14 [1,4,7,9,10,13,3,0,2,6] [] [] t211627 = true := by
  decide +kernel
def t211626 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t211626_ok : checkTreeNode 11 72 14 [1,4,7,9,10,0,3,0,2,6] [13] [] t211626 = true := by
  decide +kernel
def t191224 : CertTree := (.branch false t211764 [(1,t211765),(4,t211766)])
theorem t191224_ok : checkTreeNode 11 72 13 [1,0,4,6,0,11,8,7,2,3] [] [] t191224 = true := by
  dsimp only [t191224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211764_ok,t211765_ok,t211766_ok]
  decide +kernel
def t191223 : CertTree := (.branch false t211761 [(1,t211762),(4,t211763)])
theorem t191223_ok : checkTreeNode 11 72 13 [1,0,4,6,0,8,11,7,2,3] [] [] t191223 = true := by
  dsimp only [t191223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211761_ok,t211762_ok,t211763_ok]
  decide +kernel
def t191222 : CertTree := (.branch false t211758 [(1,t211759),(6,t211760)])
theorem t191222_ok : checkTreeNode 11 72 13 [1,0,4,6,11,8,0,7,2,3] [] [] t191222 = true := by
  dsimp only [t191222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211758_ok,t211759_ok,t211760_ok]
  decide +kernel
def t191221 : CertTree := (.branch false t211755 [(1,t211756),(6,t211757)])
theorem t191221_ok : checkTreeNode 11 72 13 [1,0,4,6,8,11,0,7,2,3] [] [] t191221 = true := by
  dsimp only [t191221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211755_ok,t211756_ok,t211757_ok]
  decide +kernel
def t191220 : CertTree := (.conflictDup 3 5 6 9)
theorem t191220_ok : checkTreeNode 11 72 13 [1,0,4,6,12,8,7,9,2,3] [] [] t191220 = true := by
  decide +kernel
def t191219 : CertTree := (.conflictDup 1 3 6 8)
theorem t191219_ok : checkTreeNode 11 72 13 [1,12,4,6,0,8,7,9,2,3] [] [] t191219 = true := by
  decide +kernel
def t191218 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191218_ok : checkTreeNode 11 72 13 [1,0,4,6,0,8,7,9,2,3] [12] [] t191218 = true := by
  decide +kernel
def t191217 : CertTree := (.conflictDup 2 5 6 10)
theorem t191217_ok : checkTreeNode 11 72 13 [1,0,4,6,12,7,8,9,2,3] [] [] t191217 = true := by
  decide +kernel
def t191216 : CertTree := (.conflictDup 1 4 6 10)
theorem t191216_ok : checkTreeNode 11 72 13 [1,12,4,6,0,7,8,9,2,3] [] [] t191216 = true := by
  decide +kernel
def t191215 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t191215_ok : checkTreeNode 11 72 13 [1,0,4,6,0,7,8,9,2,3] [12] [] t191215 = true := by
  decide +kernel
def t191214 : CertTree := (.conflictDup 3 6 6 8)
theorem t191214_ok : checkTreeNode 11 72 13 [1,0,4,6,7,8,12,9,2,3] [] [] t191214 = true := by
  decide +kernel
def t191213 : CertTree := (.conflictDup 0 2 3 5)
theorem t191213_ok : checkTreeNode 11 72 13 [1,12,4,6,7,8,0,9,2,3] [] [] t191213 = true := by
  decide +kernel
def t191212 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t191212_ok : checkTreeNode 11 72 13 [1,0,4,6,7,8,0,9,2,3] [12] [] t191212 = true := by
  decide +kernel
def t191000 : CertTree := (.conflictDup 3 5 7 10)
theorem t191000_ok : checkTreeNode 11 72 13 [1,4,0,11,9,7,3,12,2,6] [] [] t191000 = true := by
  decide +kernel
def t190999 : CertTree := (.conflictDup 1 3 4 6)
theorem t190999_ok : checkTreeNode 11 72 13 [1,4,12,11,9,7,3,0,2,6] [] [] t190999 = true := by
  decide +kernel
def t190998 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t190998_ok : checkTreeNode 11 72 13 [1,4,0,11,9,7,3,0,2,6] [12] [] t190998 = true := by
  decide +kernel
def t190997 : CertTree := (.conflictDup 3 5 7 10)
theorem t190997_ok : checkTreeNode 11 72 13 [1,4,0,9,11,7,3,12,2,6] [] [] t190997 = true := by
  decide +kernel
def t190996 : CertTree := (.conflictDup 2 4 4 7)
theorem t190996_ok : checkTreeNode 11 72 13 [1,4,12,9,11,7,3,0,2,6] [] [] t190996 = true := by
  decide +kernel
def t190995 : CertTree := (.dual 9 [(1,p 0x54a41c520c24418820c2)] [])
theorem t190995_ok : checkTreeNode 11 72 13 [1,4,0,9,11,7,3,0,2,6] [12] [] t190995 = true := by
  decide +kernel
def t190994 : CertTree := (.conflictDup 2 4 7 10)
theorem t190994_ok : checkTreeNode 11 72 13 [1,4,11,9,0,7,3,12,2,6] [] [] t190994 = true := by
  decide +kernel
def t190993 : CertTree := (.branch false t211640 [(7,t211641)])
theorem t190993_ok : checkTreeNode 11 72 13 [1,4,11,9,12,7,3,0,2,6] [] [] t190993 = true := by
  dsimp only [t190993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211640_ok,t211641_ok]
  decide +kernel
def t190992 : CertTree := (.dual 9 [(1,p 0x54a41c520c3c72902946)] [])
theorem t190992_ok : checkTreeNode 11 72 13 [1,4,11,9,0,7,3,0,2,6] [12] [] t190992 = true := by
  decide +kernel
def t190991 : CertTree := (.conflictDup 0 3 7 9)
theorem t190991_ok : checkTreeNode 11 72 13 [1,4,9,0,11,7,3,12,2,6] [] [] t190991 = true := by
  decide +kernel
def t190990 : CertTree := (.conflictDup 2 4 4 7)
theorem t190990_ok : checkTreeNode 11 72 13 [1,4,9,12,11,7,3,0,2,6] [] [] t190990 = true := by
  decide +kernel
def t190989 : CertTree := (.dual 9 [(1,p 0xa94838a41878a41842082102)] [])
theorem t190989_ok : checkTreeNode 11 72 13 [1,4,9,0,11,7,3,0,2,6] [12] [] t190989 = true := by
  decide +kernel
def t190988 : CertTree := (.conflictDup 2 4 7 10)
theorem t190988_ok : checkTreeNode 11 72 13 [1,4,9,11,0,7,3,12,2,6] [] [] t190988 = true := by
  decide +kernel
def t190987 : CertTree := (.advance 1 3 t211639)
theorem t190987_ok : checkTreeNode 11 72 13 [1,4,9,11,12,7,3,0,2,6] [] [] t190987 = true := by
  dsimp only [t190987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211639_ok]
  decide +kernel
def t190986 : CertTree := (.dual 2 [(1,p 0x9420294a)] [])
theorem t190986_ok : checkTreeNode 11 72 13 [1,4,9,11,0,7,3,0,2,6] [12] [] t190986 = true := by
  decide +kernel
def t190985 : CertTree := (.branch false t211637 [(7,t211638)])
theorem t190985_ok : checkTreeNode 11 72 13 [1,4,10,11,7,9,3,0,2,6] [] [] t190985 = true := by
  dsimp only [t190985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211637_ok,t211638_ok]
  decide +kernel
def t190984 : CertTree := (.branch false t211635 [(7,t211636)])
theorem t190984_ok : checkTreeNode 11 72 13 [1,4,10,7,11,9,3,0,2,6] [] [] t190984 = true := by
  dsimp only [t190984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211635_ok,t211636_ok]
  decide +kernel
def t190983 : CertTree := (.advance 6 8 t211634)
theorem t190983_ok : checkTreeNode 11 72 13 [1,4,0,7,9,11,3,10,2,6] [] [] t190983 = true := by
  dsimp only [t190983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211634_ok]
  decide +kernel
def t190982 : CertTree := (.advance 5 7 t211633)
theorem t190982_ok : checkTreeNode 11 72 13 [1,4,7,0,9,10,3,0,2,6] [] [] t190982 = true := by
  dsimp only [t190982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211633_ok]
  decide +kernel
def t190981 : CertTree := (.branch false t211630 [(5,t211631),(7,t211632)])
theorem t190981_ok : checkTreeNode 11 72 13 [1,4,7,10,9,0,3,0,2,6] [] [] t190981 = true := by
  dsimp only [t190981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211630_ok,t211631_ok,t211632_ok]
  decide +kernel
def t190980 : CertTree := (.advance 5 7 t211629)
theorem t190980_ok : checkTreeNode 11 72 13 [1,4,7,9,0,10,3,0,2,6] [] [] t190980 = true := by
  dsimp only [t190980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211629_ok]
  decide +kernel
def t190979 : CertTree := (.branch false t211626 [(5,t211627),(7,t211628)])
theorem t190979_ok : checkTreeNode 11 72 13 [1,4,7,9,10,0,3,0,2,6] [] [] t190979 = true := by
  dsimp only [t190979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211626_ok,t211627_ok,t211628_ok]
  decide +kernel
def t161703 : CertTree := (.advance 7 10 t191224)
theorem t161703_ok : checkTreeNode 11 72 12 [1,0,4,6,0,11,8,7,2,3] [] [] t161703 = true := by
  dsimp only [t161703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191224_ok]
  decide +kernel
def t161702 : CertTree := (.conflictDup 3 5 6 9)
theorem t161702_ok : checkTreeNode 11 72 12 [1,0,4,6,11,0,8,7,2,3] [] [] t161702 = true := by
  decide +kernel
def t161701 : CertTree := (.conflictDup 0 2 7 10)
theorem t161701_ok : checkTreeNode 11 72 12 [1,11,4,6,0,0,8,7,2,3] [] [] t161701 = true := by
  decide +kernel
def t161700 : CertTree := (.dual 30 [(1,p 0xaa2394818a3162882),(2,p 0x89e314814a3122082),(2,p 0x3cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t161700_ok : checkTreeNode 11 72 12 [1,0,4,6,0,0,8,7,2,3] [11] [] t161700 = true := by
  decide +kernel
def t161699 : CertTree := (.advance 7 10 t191223)
theorem t161699_ok : checkTreeNode 11 72 12 [1,0,4,6,0,8,11,7,2,3] [] [] t161699 = true := by
  dsimp only [t161699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191223_ok]
  decide +kernel
def t161698 : CertTree := (.advance 7 10 t191222)
theorem t161698_ok : checkTreeNode 11 72 12 [1,0,4,6,11,8,0,7,2,3] [] [] t161698 = true := by
  dsimp only [t161698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191222_ok]
  decide +kernel
def t161697 : CertTree := (.conflictDup 0 2 7 10)
theorem t161697_ok : checkTreeNode 11 72 12 [1,11,4,6,0,8,0,7,2,3] [] [] t161697 = true := by
  decide +kernel
def t161696 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t161696_ok : checkTreeNode 11 72 12 [1,0,4,6,0,8,0,7,2,3] [11] [] t161696 = true := by
  decide +kernel
def t161695 : CertTree := (.conflictDup 2 5 6 8)
theorem t161695_ok : checkTreeNode 11 72 12 [1,0,4,6,8,0,11,7,2,3] [] [] t161695 = true := by
  decide +kernel
def t161694 : CertTree := (.advance 7 10 t191221)
theorem t161694_ok : checkTreeNode 11 72 12 [1,0,4,6,8,11,0,7,2,3] [] [] t161694 = true := by
  dsimp only [t161694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191221_ok]
  decide +kernel
def t161693 : CertTree := (.conflictDup 0 2 7 10)
theorem t161693_ok : checkTreeNode 11 72 12 [1,11,4,6,8,0,0,7,2,3] [] [] t161693 = true := by
  decide +kernel
def t161692 : CertTree := (.dual 30 [(1,p 0x15548314398818c3162882),(2,p 0xaa2398a18c4122082),(2,p 0x3cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t161692_ok : checkTreeNode 11 72 12 [1,0,4,6,8,0,0,7,2,3] [11] [] t161692 = true := by
  decide +kernel
def t161691 : CertTree := (.branch false t191218 [(1,t191219),(4,t191220)])
theorem t161691_ok : checkTreeNode 11 72 12 [1,0,4,6,0,8,7,9,2,3] [] [] t161691 = true := by
  dsimp only [t161691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191218_ok,t191219_ok,t191220_ok]
  decide +kernel
def t161690 : CertTree := (.conflictDup 5 7 7 10)
theorem t161690_ok : checkTreeNode 11 72 12 [1,0,4,6,8,9,7,11,2,3] [] [] t161690 = true := by
  decide +kernel
def t161689 : CertTree := (.conflictDup 0 3 5 7)
theorem t161689_ok : checkTreeNode 11 72 12 [1,11,4,6,8,9,7,0,2,3] [] [] t161689 = true := by
  decide +kernel
def t161688 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161688_ok : checkTreeNode 11 72 12 [1,0,4,6,8,9,7,0,2,3] [11] [] t161688 = true := by
  decide +kernel
def t161687 : CertTree := (.conflictDup 0 3 7 9)
theorem t161687_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,7,11,2,3] [] [] t161687 = true := by
  decide +kernel
def t161686 : CertTree := (.conflictDup 1 4 5 7)
theorem t161686_ok : checkTreeNode 11 72 12 [1,8,4,6,0,11,7,0,2,3] [] [] t161686 = true := by
  decide +kernel
def t161685 : CertTree := (.dual 5 [(1,p 0x1525071e318a),(2,p 0x318c)] [])
theorem t161685_ok : checkTreeNode 11 72 12 [1,8,4,6,11,0,7,0,2,3] [] [] t161685 = true := by
  decide +kernel
def t161684 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t161684_ok : checkTreeNode 11 72 12 [1,8,4,6,0,0,7,0,2,3] [11] [] t161684 = true := by
  decide +kernel
def t161683 : CertTree := (.branch false t191215 [(1,t191216),(4,t191217)])
theorem t161683_ok : checkTreeNode 11 72 12 [1,0,4,6,0,7,8,9,2,3] [] [] t161683 = true := by
  dsimp only [t161683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191215_ok,t191216_ok,t191217_ok]
  decide +kernel
def t161682 : CertTree := (.conflictDup 5 7 7 10)
theorem t161682_ok : checkTreeNode 11 72 12 [1,0,4,6,8,7,9,11,2,3] [] [] t161682 = true := by
  decide +kernel
def t161681 : CertTree := (.conflictDup 0 3 5 7)
theorem t161681_ok : checkTreeNode 11 72 12 [1,11,4,6,8,7,9,0,2,3] [] [] t161681 = true := by
  decide +kernel
def t161680 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t161680_ok : checkTreeNode 11 72 12 [1,0,4,6,8,7,9,0,2,3] [11] [] t161680 = true := by
  decide +kernel
def t161679 : CertTree := (.conflictDup 0 3 7 9)
theorem t161679_ok : checkTreeNode 11 72 12 [1,8,4,6,0,7,0,11,2,3] [] [] t161679 = true := by
  decide +kernel
def t161678 : CertTree := (.conflictDup 1 4 5 7)
theorem t161678_ok : checkTreeNode 11 72 12 [1,8,4,6,0,7,11,0,2,3] [] [] t161678 = true := by
  decide +kernel
def t161677 : CertTree := (.conflictDup 1 4 4 6)
theorem t161677_ok : checkTreeNode 11 72 12 [1,8,4,6,11,7,0,0,2,3] [] [] t161677 = true := by
  decide +kernel
def t161676 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t161676_ok : checkTreeNode 11 72 12 [1,8,4,6,0,7,0,0,2,3] [11] [] t161676 = true := by
  decide +kernel
def t161675 : CertTree := (.branch false t191212 [(1,t191213),(6,t191214)])
theorem t161675_ok : checkTreeNode 11 72 12 [1,0,4,6,7,8,0,9,2,3] [] [] t161675 = true := by
  dsimp only [t161675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191212_ok,t191213_ok,t191214_ok]
  decide +kernel
def t161367 : CertTree := (.conflictDup 4 7 7 10)
theorem t161367_ok : checkTreeNode 11 72 12 [1,4,0,0,9,7,3,11,2,6] [] [] t161367 = true := by
  decide +kernel
def t161366 : CertTree := (.branch false t190998 [(2,t190999),(7,t191000)])
theorem t161366_ok : checkTreeNode 11 72 12 [1,4,0,11,9,7,3,0,2,6] [] [] t161366 = true := by
  dsimp only [t161366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190998_ok,t190999_ok,t191000_ok]
  decide +kernel
def t161365 : CertTree := (.conflictDup 0 3 4 6)
theorem t161365_ok : checkTreeNode 11 72 12 [1,4,11,0,9,7,3,0,2,6] [] [] t161365 = true := by
  decide +kernel
def t161364 : CertTree := (.dual 10003 [(1429,p 0x15290710830b24318818c2),(4285,p 0x1218c6)] [])
theorem t161364_ok : checkTreeNode 11 72 12 [1,4,0,0,9,7,3,0,2,6] [11] [] t161364 = true := by
  decide +kernel
def t161363 : CertTree := (.dual 4 [(1,p 0x1e294824318818c2)] [])
theorem t161363_ok : checkTreeNode 11 72 12 [1,4,0,9,0,7,3,11,2,6] [] [] t161363 = true := by
  decide +kernel
def t161362 : CertTree := (.branch false t190995 [(2,t190996),(7,t190997)])
theorem t161362_ok : checkTreeNode 11 72 12 [1,4,0,9,11,7,3,0,2,6] [] [] t161362 = true := by
  dsimp only [t161362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190995_ok,t190996_ok,t190997_ok]
  decide +kernel
def t161361 : CertTree := (.branch false t190992 [(4,t190993),(7,t190994)])
theorem t161361_ok : checkTreeNode 11 72 12 [1,4,11,9,0,7,3,0,2,6] [] [] t161361 = true := by
  dsimp only [t161361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190992_ok,t190993_ok,t190994_ok]
  decide +kernel
def t161360 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e394824418820c2),(1428,p 0x529418c6)] [])
theorem t161360_ok : checkTreeNode 11 72 12 [1,4,0,9,0,7,3,0,2,6] [11] [] t161360 = true := by
  decide +kernel
def t161359 : CertTree := (.conflictDup 1 3 7 9)
theorem t161359_ok : checkTreeNode 11 72 12 [1,4,9,0,0,7,3,11,2,6] [] [] t161359 = true := by
  decide +kernel
def t161358 : CertTree := (.branch false t190989 [(3,t190990),(7,t190991)])
theorem t161358_ok : checkTreeNode 11 72 12 [1,4,9,0,11,7,3,0,2,6] [] [] t161358 = true := by
  dsimp only [t161358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190989_ok,t190990_ok,t190991_ok]
  decide +kernel
def t161357 : CertTree := (.branch false t190986 [(4,t190987),(7,t190988)])
theorem t161357_ok : checkTreeNode 11 72 12 [1,4,9,11,0,7,3,0,2,6] [] [] t161357 = true := by
  dsimp only [t161357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190986_ok,t190987_ok,t190988_ok]
  decide +kernel
def t161356 : CertTree := (.dual 8 [(1,p 0x2a520e21061e68a41842082102),(1,p 0x21081a2108)] [])
theorem t161356_ok : checkTreeNode 11 72 12 [1,4,9,0,0,7,3,0,2,6] [11] [] t161356 = true := by
  decide +kernel
def t161355 : CertTree := (.conflictDup 4 7 7 10)
theorem t161355_ok : checkTreeNode 11 72 12 [1,4,0,10,7,9,3,11,2,6] [] [] t161355 = true := by
  decide +kernel
def t161354 : CertTree := (.conflictDup 0 3 4 6)
theorem t161354_ok : checkTreeNode 11 72 12 [1,4,11,10,7,9,3,0,2,6] [] [] t161354 = true := by
  decide +kernel
def t161353 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t161353_ok : checkTreeNode 11 72 12 [1,4,0,10,7,9,3,0,2,6] [11] [] t161353 = true := by
  decide +kernel
def t161352 : CertTree := (.conflictDup 4 7 7 10)
theorem t161352_ok : checkTreeNode 11 72 12 [1,4,10,0,7,9,3,11,2,6] [] [] t161352 = true := by
  decide +kernel
def t161351 : CertTree := (.advance 5 7 t190985)
theorem t161351_ok : checkTreeNode 11 72 12 [1,4,10,11,7,9,3,0,2,6] [] [] t161351 = true := by
  dsimp only [t161351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190985_ok]
  decide +kernel
def t161350 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t161350_ok : checkTreeNode 11 72 12 [1,4,10,0,7,9,3,0,2,6] [11] [] t161350 = true := by
  decide +kernel
def t161349 : CertTree := (.conflictDup 4 6 7 10)
theorem t161349_ok : checkTreeNode 11 72 12 [1,4,0,9,7,11,3,10,2,6] [] [] t161349 = true := by
  decide +kernel
def t161348 : CertTree := (.conflictDup 1 3 6 9)
theorem t161348_ok : checkTreeNode 11 72 12 [1,4,11,9,7,0,3,10,2,6] [] [] t161348 = true := by
  decide +kernel
def t161347 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t161347_ok : checkTreeNode 11 72 12 [1,4,0,9,7,0,3,10,2,6] [11] [] t161347 = true := by
  decide +kernel
def t161346 : CertTree := (.conflictDup 5 7 7 9)
theorem t161346_ok : checkTreeNode 11 72 12 [1,4,0,9,7,10,3,11,2,6] [] [] t161346 = true := by
  decide +kernel
def t161345 : CertTree := (.conflictDup 2 4 4 7)
theorem t161345_ok : checkTreeNode 11 72 12 [1,4,11,9,7,10,3,0,2,6] [] [] t161345 = true := by
  decide +kernel
def t161344 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c2c418820c2),(1,p 0x18c6)] [])
theorem t161344_ok : checkTreeNode 11 72 12 [1,4,0,9,7,10,3,0,2,6] [11] [] t161344 = true := by
  decide +kernel
def t161343 : CertTree := (.conflictDup 2 4 7 10)
theorem t161343_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,3,11,2,6] [] [] t161343 = true := by
  decide +kernel
def t161342 : CertTree := (.conflictDup 1 3 5 7)
theorem t161342_ok : checkTreeNode 11 72 12 [1,4,10,9,7,11,3,0,2,6] [] [] t161342 = true := by
  decide +kernel
def t161341 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t161341_ok : checkTreeNode 11 72 12 [1,4,10,9,7,0,3,0,2,6] [11] [] t161341 = true := by
  decide +kernel
def t161340 : CertTree := (.conflictDup 2 4 7 10)
theorem t161340_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,3,11,2,6] [] [] t161340 = true := by
  decide +kernel
def t161339 : CertTree := (.conflictDup 0 3 5 7)
theorem t161339_ok : checkTreeNode 11 72 12 [1,4,9,10,7,11,3,0,2,6] [] [] t161339 = true := by
  decide +kernel
def t161338 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t161338_ok : checkTreeNode 11 72 12 [1,4,9,10,7,0,3,0,2,6] [11] [] t161338 = true := by
  decide +kernel
def t161337 : CertTree := (.conflictDup 4 6 7 10)
theorem t161337_ok : checkTreeNode 11 72 12 [1,4,0,7,10,9,3,11,2,6] [] [] t161337 = true := by
  decide +kernel
def t161336 : CertTree := (.conflictDup 1 4 4 7)
theorem t161336_ok : checkTreeNode 11 72 12 [1,4,11,7,10,9,3,0,2,6] [] [] t161336 = true := by
  decide +kernel
def t161335 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c34418820c2)] [])
theorem t161335_ok : checkTreeNode 11 72 12 [1,4,0,7,10,9,3,0,2,6] [11] [] t161335 = true := by
  decide +kernel
def t161334 : CertTree := (.conflictDup 0 4 6 10)
theorem t161334_ok : checkTreeNode 11 72 12 [1,4,10,7,0,9,3,11,2,6] [] [] t161334 = true := by
  decide +kernel
def t161333 : CertTree := (.advance 5 7 t190984)
theorem t161333_ok : checkTreeNode 11 72 12 [1,4,10,7,11,9,3,0,2,6] [] [] t161333 = true := by
  dsimp only [t161333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190984_ok]
  decide +kernel
def t161332 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t161332_ok : checkTreeNode 11 72 12 [1,4,10,7,0,9,3,0,2,6] [11] [] t161332 = true := by
  decide +kernel
def t161331 : CertTree := (.advance 7 9 t190983)
theorem t161331_ok : checkTreeNode 11 72 12 [1,4,0,7,9,11,3,10,2,6] [] [] t161331 = true := by
  dsimp only [t161331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190983_ok]
  decide +kernel
def t161330 : CertTree := (.conflictDup 2 4 7 10)
theorem t161330_ok : checkTreeNode 11 72 12 [1,4,11,7,9,0,3,10,2,6] [] [] t161330 = true := by
  decide +kernel
def t161329 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t161329_ok : checkTreeNode 11 72 12 [1,4,0,7,9,0,3,10,2,6] [11] [] t161329 = true := by
  decide +kernel
def t161328 : CertTree := (.conflictDup 4 6 7 10)
theorem t161328_ok : checkTreeNode 11 72 12 [1,4,0,7,9,10,3,11,2,6] [] [] t161328 = true := by
  decide +kernel
def t161327 : CertTree := (.conflictDup 1 4 4 7)
theorem t161327_ok : checkTreeNode 11 72 12 [1,4,11,7,9,10,3,0,2,6] [] [] t161327 = true := by
  decide +kernel
def t161326 : CertTree := (.dual 10003 [(1429,p 0x54a41c420c24418820c2),(1428,p 0x18c6)] [])
theorem t161326_ok : checkTreeNode 11 72 12 [1,4,0,7,9,10,3,0,2,6] [11] [] t161326 = true := by
  decide +kernel
def t161325 : CertTree := (.conflictDup 0 4 6 10)
theorem t161325_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,3,11,2,6] [] [] t161325 = true := by
  decide +kernel
def t161324 : CertTree := (.conflictDup 1 3 5 7)
theorem t161324_ok : checkTreeNode 11 72 12 [1,4,10,7,9,11,3,0,2,6] [] [] t161324 = true := by
  decide +kernel
def t161323 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161323_ok : checkTreeNode 11 72 12 [1,4,10,7,9,0,3,0,2,6] [11] [] t161323 = true := by
  decide +kernel
def t161322 : CertTree := (.conflictDup 1 3 7 9)
theorem t161322_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,3,11,2,6] [] [] t161322 = true := by
  decide +kernel
def t161321 : CertTree := (.conflictDup 0 3 5 7)
theorem t161321_ok : checkTreeNode 11 72 12 [1,4,9,7,10,11,3,0,2,6] [] [] t161321 = true := by
  decide +kernel
def t161320 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t161320_ok : checkTreeNode 11 72 12 [1,4,9,7,10,0,3,0,2,6] [11] [] t161320 = true := by
  decide +kernel
def t161319 : CertTree := (.advance 0 3 t190982)
theorem t161319_ok : checkTreeNode 11 72 12 [1,4,7,0,9,10,3,0,2,6] [] [] t161319 = true := by
  dsimp only [t161319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190982_ok]
  decide +kernel
def t161318 : CertTree := (.advance 0 3 t190981)
theorem t161318_ok : checkTreeNode 11 72 12 [1,4,7,10,9,0,3,0,2,6] [] [] t161318 = true := by
  dsimp only [t161318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190981_ok]
  decide +kernel
def t161317 : CertTree := (.advance 0 3 t190980)
theorem t161317_ok : checkTreeNode 11 72 12 [1,4,7,9,0,10,3,0,2,6] [] [] t161317 = true := by
  dsimp only [t161317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190980_ok]
  decide +kernel
def t161316 : CertTree := (.advance 0 3 t190979)
theorem t161316_ok : checkTreeNode 11 72 12 [1,4,7,9,10,0,3,0,2,6] [] [] t161316 = true := by
  dsimp only [t161316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190979_ok]
  decide +kernel
def t125383 : CertTree := (.branch false t161700 [(1,t161701),(4,t161702),(5,t161703)])
theorem t125383_ok : checkTreeNode 11 72 11 [1,0,4,6,0,0,8,7,2,3] [] [] t125383 = true := by
  dsimp only [t125383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161700_ok,t161701_ok,t161702_ok,t161703_ok]
  decide +kernel
def t125382 : CertTree := (.branch false t161696 [(1,t161697),(4,t161698),(6,t161699)])
theorem t125382_ok : checkTreeNode 11 72 11 [1,0,4,6,0,8,0,7,2,3] [] [] t125382 = true := by
  dsimp only [t125382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161696_ok,t161697_ok,t161698_ok,t161699_ok]
  decide +kernel
def t125381 : CertTree := (.branch false t161692 [(1,t161693),(5,t161694),(6,t161695)])
theorem t125381_ok : checkTreeNode 11 72 11 [1,0,4,6,8,0,0,7,2,3] [] [] t125381 = true := by
  dsimp only [t125381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161692_ok,t161693_ok,t161694_ok,t161695_ok]
  decide +kernel
def t125380 : CertTree := (.advance 7 9 t161691)
theorem t125380_ok : checkTreeNode 11 72 11 [1,0,4,6,0,8,7,9,2,3] [] [] t125380 = true := by
  dsimp only [t125380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161691_ok]
  decide +kernel
def t125379 : CertTree := (.branch false t161688 [(1,t161689),(7,t161690)])
theorem t125379_ok : checkTreeNode 11 72 11 [1,0,4,6,8,9,7,0,2,3] [] [] t125379 = true := by
  dsimp only [t125379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161688_ok,t161689_ok,t161690_ok]
  decide +kernel
def t125378 : CertTree := (.branch false t161684 [(4,t161685),(5,t161686),(7,t161687)])
theorem t125378_ok : checkTreeNode 11 72 11 [1,8,4,6,0,0,7,0,2,3] [] [] t125378 = true := by
  dsimp only [t125378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161684_ok,t161685_ok,t161686_ok,t161687_ok]
  decide +kernel
def t125377 : CertTree := (.advance 7 9 t161683)
theorem t125377_ok : checkTreeNode 11 72 11 [1,0,4,6,0,7,8,9,2,3] [] [] t125377 = true := by
  dsimp only [t125377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161683_ok]
  decide +kernel
def t125376 : CertTree := (.branch false t161680 [(1,t161681),(7,t161682)])
theorem t125376_ok : checkTreeNode 11 72 11 [1,0,4,6,8,7,9,0,2,3] [] [] t125376 = true := by
  dsimp only [t125376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161680_ok,t161681_ok,t161682_ok]
  decide +kernel
def t125375 : CertTree := (.branch false t161676 [(4,t161677),(6,t161678),(7,t161679)])
theorem t125375_ok : checkTreeNode 11 72 11 [1,8,4,6,0,7,0,0,2,3] [] [] t125375 = true := by
  dsimp only [t125375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161676_ok,t161677_ok,t161678_ok,t161679_ok]
  decide +kernel
def t125374 : CertTree := (.advance 7 9 t161675)
theorem t125374_ok : checkTreeNode 11 72 11 [1,0,4,6,7,8,0,9,2,3] [] [] t125374 = true := by
  dsimp only [t125374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161675_ok]
  decide +kernel
def t124997 : CertTree := (.branch false t161364 [(2,t161365),(3,t161366),(7,t161367)])
theorem t124997_ok : checkTreeNode 11 72 11 [1,4,0,0,9,7,3,0,2,6] [] [] t124997 = true := by
  dsimp only [t124997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161364_ok,t161365_ok,t161366_ok,t161367_ok]
  decide +kernel
def t124996 : CertTree := (.branch false t161360 [(2,t161361),(4,t161362),(7,t161363)])
theorem t124996_ok : checkTreeNode 11 72 11 [1,4,0,9,0,7,3,0,2,6] [] [] t124996 = true := by
  dsimp only [t124996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161360_ok,t161361_ok,t161362_ok,t161363_ok]
  decide +kernel
def t124995 : CertTree := (.branch false t161356 [(3,t161357),(4,t161358),(7,t161359)])
theorem t124995_ok : checkTreeNode 11 72 11 [1,4,9,0,0,7,3,0,2,6] [] [] t124995 = true := by
  dsimp only [t124995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161356_ok,t161357_ok,t161358_ok,t161359_ok]
  decide +kernel
def t124994 : CertTree := (.conflictDup 5 7 7 9)
theorem t124994_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,3,10,2,6] [] [] t124994 = true := by
  decide +kernel
def t124993 : CertTree := (.branch false t161353 [(2,t161354),(7,t161355)])
theorem t124993_ok : checkTreeNode 11 72 11 [1,4,0,10,7,9,3,0,2,6] [] [] t124993 = true := by
  dsimp only [t124993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161353_ok,t161354_ok,t161355_ok]
  decide +kernel
def t124992 : CertTree := (.branch false t161350 [(3,t161351),(7,t161352)])
theorem t124992_ok : checkTreeNode 11 72 11 [1,4,10,0,7,9,3,0,2,6] [] [] t124992 = true := by
  dsimp only [t124992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161350_ok,t161351_ok,t161352_ok]
  decide +kernel
def t124991 : CertTree := (.dual 5 [(1,p 0xa92838d24318818c2),(1,p 0x1218c6)] [])
theorem t124991_ok : checkTreeNode 11 72 11 [1,4,0,0,7,9,3,0,2,6] [10] [] t124991 = true := by
  decide +kernel
def t124990 : CertTree := (.branch false t161347 [(2,t161348),(5,t161349)])
theorem t124990_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,3,10,2,6] [] [] t124990 = true := by
  dsimp only [t124990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161347_ok,t161348_ok,t161349_ok]
  decide +kernel
def t124989 : CertTree := (.branch false t161344 [(2,t161345),(7,t161346)])
theorem t124989_ok : checkTreeNode 11 72 11 [1,4,0,9,7,10,3,0,2,6] [] [] t124989 = true := by
  dsimp only [t124989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161344_ok,t161345_ok,t161346_ok]
  decide +kernel
def t124988 : CertTree := (.branch false t161341 [(5,t161342),(7,t161343)])
theorem t124988_ok : checkTreeNode 11 72 11 [1,4,10,9,7,0,3,0,2,6] [] [] t124988 = true := by
  dsimp only [t124988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161341_ok,t161342_ok,t161343_ok]
  decide +kernel
def t124987 : CertTree := (.dual 6 [(1,p 0x1529071e398a24418820c2)] [])
theorem t124987_ok : checkTreeNode 11 72 11 [1,4,0,9,7,0,3,0,2,6] [10] [] t124987 = true := by
  decide +kernel
def t124986 : CertTree := (.conflictDup 1 3 6 8)
theorem t124986_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,3,10,2,6] [] [] t124986 = true := by
  decide +kernel
def t124985 : CertTree := (.conflictDup 1 3 5 7)
theorem t124985_ok : checkTreeNode 11 72 11 [1,4,9,0,7,10,3,0,2,6] [] [] t124985 = true := by
  decide +kernel
def t124984 : CertTree := (.branch false t161338 [(5,t161339),(7,t161340)])
theorem t124984_ok : checkTreeNode 11 72 11 [1,4,9,10,7,0,3,0,2,6] [] [] t124984 = true := by
  dsimp only [t124984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161338_ok,t161339_ok,t161340_ok]
  decide +kernel
def t124983 : CertTree := (.dual 10000 [(833,p 0x2a520e3c731458a41842082102),(1667,p 0x990838f1cc5162106)] [])
theorem t124983_ok : checkTreeNode 11 72 11 [1,4,9,0,7,0,3,0,2,6] [10] [] t124983 = true := by
  decide +kernel
def t124982 : CertTree := (.dual 4 [(1,p 0x1a294824318818c2),(1,p 0x294a)] [])
theorem t124982_ok : checkTreeNode 11 72 11 [1,4,0,7,0,10,3,9,2,6] [] [] t124982 = true := by
  decide +kernel
def t124981 : CertTree := (.conflictDup 3 5 7 10)
theorem t124981_ok : checkTreeNode 11 72 11 [1,4,0,7,10,0,3,9,2,6] [] [] t124981 = true := by
  decide +kernel
def t124980 : CertTree := (.conflictDup 2 4 7 10)
theorem t124980_ok : checkTreeNode 11 72 11 [1,4,10,7,0,0,3,9,2,6] [] [] t124980 = true := by
  decide +kernel
def t124979 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t124979_ok : checkTreeNode 11 72 11 [1,4,0,7,0,0,3,9,2,6] [10] [] t124979 = true := by
  decide +kernel
def t124978 : CertTree := (.conflictDup 5 7 7 9)
theorem t124978_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,3,10,2,6] [] [] t124978 = true := by
  decide +kernel
def t124977 : CertTree := (.branch false t161335 [(2,t161336),(7,t161337)])
theorem t124977_ok : checkTreeNode 11 72 11 [1,4,0,7,10,9,3,0,2,6] [] [] t124977 = true := by
  dsimp only [t124977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161335_ok,t161336_ok,t161337_ok]
  decide +kernel
def t124976 : CertTree := (.branch false t161332 [(4,t161333),(7,t161334)])
theorem t124976_ok : checkTreeNode 11 72 11 [1,4,10,7,0,9,3,0,2,6] [] [] t124976 = true := by
  dsimp only [t124976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161332_ok,t161333_ok,t161334_ok]
  decide +kernel
def t124975 : CertTree := (.dual 10003 [(1429,p 0x2a520e21061e314824418820c2),(1428,p 0x529418c6),(1429,p 0x294a)] [])
theorem t124975_ok : checkTreeNode 11 72 11 [1,4,0,7,0,9,3,0,2,6] [10] [] t124975 = true := by
  decide +kernel
def t124974 : CertTree := (.branch false t161329 [(2,t161330),(5,t161331)])
theorem t124974_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,3,10,2,6] [] [] t124974 = true := by
  dsimp only [t124974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161329_ok,t161330_ok,t161331_ok]
  decide +kernel
def t124973 : CertTree := (.branch false t161326 [(2,t161327),(7,t161328)])
theorem t124973_ok : checkTreeNode 11 72 11 [1,4,0,7,9,10,3,0,2,6] [] [] t124973 = true := by
  dsimp only [t124973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161326_ok,t161327_ok,t161328_ok]
  decide +kernel
def t124972 : CertTree := (.branch false t161323 [(5,t161324),(7,t161325)])
theorem t124972_ok : checkTreeNode 11 72 11 [1,4,10,7,9,0,3,0,2,6] [] [] t124972 = true := by
  dsimp only [t124972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161323_ok,t161324_ok,t161325_ok]
  decide +kernel
def t124971 : CertTree := (.dual 6 [(1,p 0x1529071e398a24418820c2)] [])
theorem t124971_ok : checkTreeNode 11 72 11 [1,4,0,7,9,0,3,0,2,6] [10] [] t124971 = true := by
  decide +kernel
def t124970 : CertTree := (.conflictDup 0 4 6 10)
theorem t124970_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,3,10,2,6] [] [] t124970 = true := by
  decide +kernel
def t124969 : CertTree := (.conflictDup 1 3 5 7)
theorem t124969_ok : checkTreeNode 11 72 11 [1,4,9,7,0,10,3,0,2,6] [] [] t124969 = true := by
  decide +kernel
def t124968 : CertTree := (.branch false t161320 [(5,t161321),(7,t161322)])
theorem t124968_ok : checkTreeNode 11 72 11 [1,4,9,7,10,0,3,0,2,6] [] [] t124968 = true := by
  dsimp only [t124968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161320_ok,t161321_ok,t161322_ok]
  decide +kernel
def t124967 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t124967_ok : checkTreeNode 11 72 11 [1,4,9,7,0,0,3,0,2,6] [10] [] t124967 = true := by
  decide +kernel
def t124966 : CertTree := (.conflictDup 0 3 7 9)
theorem t124966_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,3,10,2,6] [] [] t124966 = true := by
  decide +kernel
def t124965 : CertTree := (.advance 1 3 t161319)
theorem t124965_ok : checkTreeNode 11 72 11 [1,4,7,0,9,10,3,0,2,6] [] [] t124965 = true := by
  dsimp only [t124965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161319_ok]
  decide +kernel
def t124964 : CertTree := (.advance 1 3 t161318)
theorem t124964_ok : checkTreeNode 11 72 11 [1,4,7,10,9,0,3,0,2,6] [] [] t124964 = true := by
  dsimp only [t124964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161318_ok]
  decide +kernel
def t124963 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t124963_ok : checkTreeNode 11 72 11 [1,4,7,0,9,0,3,0,2,6] [10] [] t124963 = true := by
  decide +kernel
def t124962 : CertTree := (.conflictDup 0 3 7 9)
theorem t124962_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,3,10,2,6] [] [] t124962 = true := by
  decide +kernel
def t124961 : CertTree := (.advance 1 3 t161317)
theorem t124961_ok : checkTreeNode 11 72 11 [1,4,7,9,0,10,3,0,2,6] [] [] t124961 = true := by
  dsimp only [t124961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161317_ok]
  decide +kernel
def t124960 : CertTree := (.advance 1 3 t161316)
theorem t124960_ok : checkTreeNode 11 72 11 [1,4,7,9,10,0,3,0,2,6] [] [] t124960 = true := by
  dsimp only [t124960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161316_ok]
  decide +kernel
def t124959 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t124959_ok : checkTreeNode 11 72 11 [1,4,7,9,0,0,3,0,2,6] [10] [] t124959 = true := by
  decide +kernel
def t86454 : CertTree := (.advance 2 4 t125383)
theorem t86454_ok : checkTreeNode 11 72 10 [1,0,4,6,0,0,8,7,2,3] [] [] t86454 = true := by
  dsimp only [t86454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125383_ok]
  decide +kernel
def t86453 : CertTree := (.advance 2 4 t125382)
theorem t86453_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,0,7,2,3] [] [] t86453 = true := by
  dsimp only [t86453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125382_ok]
  decide +kernel
def t86452 : CertTree := (.advance 2 4 t125381)
theorem t86452_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,0,7,2,3] [] [] t86452 = true := by
  dsimp only [t86452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125381_ok]
  decide +kernel
def t86451 : CertTree := (.advance 2 4 t125380)
theorem t86451_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,7,9,2,3] [] [] t86451 = true := by
  dsimp only [t86451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125380_ok]
  decide +kernel
def t86450 : CertTree := (.conflictDup 3 5 5 7)
theorem t86450_ok : checkTreeNode 11 72 10 [1,0,4,6,9,8,7,0,2,3] [] [] t86450 = true := by
  decide +kernel
def t86449 : CertTree := (.conflictDup 0 2 2 4)
theorem t86449_ok : checkTreeNode 11 72 10 [1,9,4,6,0,8,7,0,2,3] [] [] t86449 = true := by
  decide +kernel
def t86448 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86448_ok : checkTreeNode 11 72 10 [1,0,4,6,0,8,7,0,2,3] [9] [] t86448 = true := by
  decide +kernel
def t86447 : CertTree := (.conflictDup 3 5 7 10)
theorem t86447_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,7,9,2,3] [] [] t86447 = true := by
  decide +kernel
def t86446 : CertTree := (.advance 2 4 t125379)
theorem t86446_ok : checkTreeNode 11 72 10 [1,0,4,6,8,9,7,0,2,3] [] [] t86446 = true := by
  dsimp only [t86446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125379_ok]
  decide +kernel
def t86445 : CertTree := (.conflictDup 0 3 3 5)
theorem t86445_ok : checkTreeNode 11 72 10 [1,9,4,6,8,0,7,0,2,3] [] [] t86445 = true := by
  decide +kernel
def t86444 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86444_ok : checkTreeNode 11 72 10 [1,0,4,6,8,0,7,0,2,3] [9] [] t86444 = true := by
  decide +kernel
def t86443 : CertTree := (.advance 2 4 t125378)
theorem t86443_ok : checkTreeNode 11 72 10 [1,8,4,6,0,0,7,0,2,3] [] [] t86443 = true := by
  dsimp only [t86443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125378_ok]
  decide +kernel
def t86442 : CertTree := (.advance 2 4 t125377)
theorem t86442_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,8,9,2,3] [] [] t86442 = true := by
  dsimp only [t86442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125377_ok]
  decide +kernel
def t86441 : CertTree := (.conflictDup 3 5 5 7)
theorem t86441_ok : checkTreeNode 11 72 10 [1,0,4,6,9,7,8,0,2,3] [] [] t86441 = true := by
  decide +kernel
def t86440 : CertTree := (.conflictDup 0 2 2 4)
theorem t86440_ok : checkTreeNode 11 72 10 [1,9,4,6,0,7,8,0,2,3] [] [] t86440 = true := by
  decide +kernel
def t86439 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t86439_ok : checkTreeNode 11 72 10 [1,0,4,6,0,7,8,0,2,3] [9] [] t86439 = true := by
  decide +kernel
def t86438 : CertTree := (.conflictDup 3 5 7 10)
theorem t86438_ok : checkTreeNode 11 72 10 [1,0,4,6,8,7,0,9,2,3] [] [] t86438 = true := by
  decide +kernel
def t86437 : CertTree := (.advance 2 4 t125376)
theorem t86437_ok : checkTreeNode 11 72 10 [1,0,4,6,8,7,9,0,2,3] [] [] t86437 = true := by
  dsimp only [t86437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125376_ok]
  decide +kernel
def t86436 : CertTree := (.conflictDup 0 3 3 5)
theorem t86436_ok : checkTreeNode 11 72 10 [1,9,4,6,8,7,0,0,2,3] [] [] t86436 = true := by
  decide +kernel
def t86435 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86435_ok : checkTreeNode 11 72 10 [1,0,4,6,8,7,0,0,2,3] [9] [] t86435 = true := by
  decide +kernel
def t86434 : CertTree := (.advance 2 4 t125375)
theorem t86434_ok : checkTreeNode 11 72 10 [1,8,4,6,0,7,0,0,2,3] [] [] t86434 = true := by
  dsimp only [t86434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125375_ok]
  decide +kernel
def t86433 : CertTree := (.conflictDup 2 5 6 8)
theorem t86433_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,8,9,2,3] [] [] t86433 = true := by
  decide +kernel
def t86432 : CertTree := (.conflictDup 2 5 5 7)
theorem t86432_ok : checkTreeNode 11 72 10 [1,0,4,6,7,9,8,0,2,3] [] [] t86432 = true := by
  decide +kernel
def t86431 : CertTree := (.conflictDup 1 3 3 5)
theorem t86431_ok : checkTreeNode 11 72 10 [1,9,4,6,7,0,8,0,2,3] [] [] t86431 = true := by
  decide +kernel
def t86430 : CertTree := (.dual 30 [(1,p 0x2a520e548314398818c3162882),(2,p 0x15290722398a18c4122082),(2,p 0x14840f18c50e1882),(1,p 0x18c60a1082)] [])
theorem t86430_ok : checkTreeNode 11 72 10 [1,0,4,6,7,0,8,0,2,3] [9] [] t86430 = true := by
  decide +kernel
def t86429 : CertTree := (.advance 2 4 t125374)
theorem t86429_ok : checkTreeNode 11 72 10 [1,0,4,6,7,8,0,9,2,3] [] [] t86429 = true := by
  dsimp only [t86429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125374_ok]
  decide +kernel
def t86428 : CertTree := (.conflictDup 2 5 5 7)
theorem t86428_ok : checkTreeNode 11 72 10 [1,0,4,6,7,8,9,0,2,3] [] [] t86428 = true := by
  decide +kernel
def t86427 : CertTree := (.conflictDup 1 3 3 5)
theorem t86427_ok : checkTreeNode 11 72 10 [1,9,4,6,7,8,0,0,2,3] [] [] t86427 = true := by
  decide +kernel
def t86426 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86426_ok : checkTreeNode 11 72 10 [1,0,4,6,7,8,0,0,2,3] [9] [] t86426 = true := by
  decide +kernel
def t86068 : CertTree := (.dual 5 [(1,p 0x3c924318818c2),(1,p 0x59218c6),(1,p 0x162108),(1,p 0x2108)] [])
theorem t86068_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,3,9,2,6] [] [] t86068 = true := by
  decide +kernel
def t86067 : CertTree := (.advance 5 7 t124997)
theorem t86067_ok : checkTreeNode 11 72 10 [1,4,0,0,9,7,3,0,2,6] [] [] t86067 = true := by
  dsimp only [t86067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124997_ok]
  decide +kernel
def t86066 : CertTree := (.advance 5 7 t124996)
theorem t86066_ok : checkTreeNode 11 72 10 [1,4,0,9,0,7,3,0,2,6] [] [] t86066 = true := by
  dsimp only [t86066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124996_ok]
  decide +kernel
def t86065 : CertTree := (.advance 5 7 t124995)
theorem t86065_ok : checkTreeNode 11 72 10 [1,4,9,0,0,7,3,0,2,6] [] [] t86065 = true := by
  dsimp only [t86065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124995_ok]
  decide +kernel
def t86064 : CertTree := (.dual 10 [(1,p 0x54a41c4a0c3cd24418820c2),(1,p 0x4a103491c318818c2),(1,p 0x59218c6),(2,p 0x162108)] [])
theorem t86064_ok : checkTreeNode 11 72 10 [1,4,0,0,0,7,3,0,2,6] [9] [] t86064 = true := by
  decide +kernel
def t86063 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t86063_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,3,9,2,6] [] [] t86063 = true := by
  decide +kernel
def t86062 : CertTree := (.branch false t124991 [(2,t124992),(3,t124993),(7,t124994)])
theorem t86062_ok : checkTreeNode 11 72 10 [1,4,0,0,7,9,3,0,2,6] [] [] t86062 = true := by
  dsimp only [t86062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124991_ok,t124992_ok,t124993_ok,t124994_ok]
  decide +kernel
def t86061 : CertTree := (.branch false t124987 [(2,t124988),(5,t124989),(7,t124990)])
theorem t86061_ok : checkTreeNode 11 72 10 [1,4,0,9,7,0,3,0,2,6] [] [] t86061 = true := by
  dsimp only [t86061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124987_ok,t124988_ok,t124989_ok,t124990_ok]
  decide +kernel
def t86060 : CertTree := (.branch false t124983 [(3,t124984),(5,t124985),(7,t124986)])
theorem t86060_ok : checkTreeNode 11 72 10 [1,4,9,0,7,0,3,0,2,6] [] [] t86060 = true := by
  dsimp only [t86060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124983_ok,t124984_ok,t124985_ok,t124986_ok]
  decide +kernel
def t86059 : CertTree := (.dual 10001 [(521,p 0x54a41c992628f2c518828c2),(312,p 0x54a41c78e628f2c518828c2),(417,p 0x54941c78e628b1c318818c2),(417,p 0x942078c628b1c318818c2)] [])
theorem t86059_ok : checkTreeNode 11 72 10 [1,4,0,0,7,0,3,0,2,6] [9] [] t86059 = true := by
  decide +kernel
def t86058 : CertTree := (.branch false t124979 [(2,t124980),(4,t124981),(5,t124982)])
theorem t86058_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,3,9,2,6] [] [] t86058 = true := by
  dsimp only [t86058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124979_ok,t124980_ok,t124981_ok,t124982_ok]
  decide +kernel
def t86057 : CertTree := (.branch false t124975 [(2,t124976),(4,t124977),(7,t124978)])
theorem t86057_ok : checkTreeNode 11 72 10 [1,4,0,7,0,9,3,0,2,6] [] [] t86057 = true := by
  dsimp only [t86057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124975_ok,t124976_ok,t124977_ok,t124978_ok]
  decide +kernel
def t86056 : CertTree := (.branch false t124971 [(2,t124972),(5,t124973),(7,t124974)])
theorem t86056_ok : checkTreeNode 11 72 10 [1,4,0,7,9,0,3,0,2,6] [] [] t86056 = true := by
  dsimp only [t86056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124971_ok,t124972_ok,t124973_ok,t124974_ok]
  decide +kernel
def t86055 : CertTree := (.branch false t124967 [(4,t124968),(5,t124969),(7,t124970)])
theorem t86055_ok : checkTreeNode 11 72 10 [1,4,9,7,0,0,3,0,2,6] [] [] t86055 = true := by
  dsimp only [t86055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124967_ok,t124968_ok,t124969_ok,t124970_ok]
  decide +kernel
def t86054 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t86054_ok : checkTreeNode 11 72 10 [1,4,0,7,0,0,3,0,2,6] [9] [] t86054 = true := by
  decide +kernel
def t86053 : CertTree := (.conflictDup 1 3 7 9)
theorem t86053_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,3,9,2,6] [] [] t86053 = true := by
  decide +kernel
def t86052 : CertTree := (.conflictDup 0 3 5 7)
theorem t86052_ok : checkTreeNode 11 72 10 [1,4,7,0,0,9,3,0,2,6] [] [] t86052 = true := by
  decide +kernel
def t86051 : CertTree := (.branch false t124963 [(3,t124964),(5,t124965),(7,t124966)])
theorem t86051_ok : checkTreeNode 11 72 10 [1,4,7,0,9,0,3,0,2,6] [] [] t86051 = true := by
  dsimp only [t86051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124963_ok,t124964_ok,t124965_ok,t124966_ok]
  decide +kernel
def t86050 : CertTree := (.branch false t124959 [(4,t124960),(5,t124961),(7,t124962)])
theorem t86050_ok : checkTreeNode 11 72 10 [1,4,7,9,0,0,3,0,2,6] [] [] t86050 = true := by
  dsimp only [t86050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124959_ok,t124960_ok,t124961_ok,t124962_ok]
  decide +kernel
def t86049 : CertTree := (.dual 30 [(1,p 0x54a41caa278c41852082902),(2,p 0x54a41c89e68a41842082102),(2,p 0xa42079a2908),(1,p 0x6962108)] [])
theorem t86049_ok : checkTreeNode 11 72 10 [1,4,7,0,0,0,3,0,2,6] [9] [] t86049 = true := by
  decide +kernel
def t51965 : CertTree := (.advance 7 9 t86454)
theorem t51965_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,8,7,2,3] [] [] t51965 = true := by
  dsimp only [t51965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86454_ok]
  decide +kernel
def t51964 : CertTree := (.advance 7 9 t86453)
theorem t51964_ok : checkTreeNode 11 72 9 [1,0,4,6,0,8,0,7,2,3] [] [] t51964 = true := by
  dsimp only [t51964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86453_ok]
  decide +kernel
def t51963 : CertTree := (.advance 7 9 t86452)
theorem t51963_ok : checkTreeNode 11 72 9 [1,0,4,6,8,0,0,7,2,3] [] [] t51963 = true := by
  dsimp only [t51963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86452_ok]
  decide +kernel
def t51962 : CertTree := (.conflictDup 1 3 7 10)
theorem t51962_ok : checkTreeNode 11 72 9 [1,8,4,6,0,0,0,7,2,3] [] [] t51962 = true := by
  decide +kernel
def t51961 : CertTree := (.dual 30 [(1,p 0x2aaa2394818a3162882),(2,p 0x2a89e314814a3122082),(2,p 0xf3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t51961_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,0,7,2,3] [8] [] t51961 = true := by
  decide +kernel
def t51960 : CertTree := (.conflictDup 2 4 7 9)
theorem t51960_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,7,8,2,3] [] [] t51960 = true := by
  decide +kernel
def t51959 : CertTree := (.branch false t86448 [(1,t86449),(4,t86450),(7,t86451)])
theorem t51959_ok : checkTreeNode 11 72 9 [1,0,4,6,0,8,7,0,2,3] [] [] t51959 = true := by
  dsimp only [t51959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86448_ok,t86449_ok,t86450_ok,t86451_ok]
  decide +kernel
def t51958 : CertTree := (.branch false t86444 [(1,t86445),(5,t86446),(7,t86447)])
theorem t51958_ok : checkTreeNode 11 72 9 [1,0,4,6,8,0,7,0,2,3] [] [] t51958 = true := by
  dsimp only [t51958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86444_ok,t86445_ok,t86446_ok,t86447_ok]
  decide +kernel
def t51957 : CertTree := (.advance 0 2 t86443)
theorem t51957_ok : checkTreeNode 11 72 9 [1,8,4,6,0,0,7,0,2,3] [] [] t51957 = true := by
  dsimp only [t51957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86443_ok]
  decide +kernel
def t51956 : CertTree := (.dual 30 [(1,p 0x54a41caa2394818a3162882),(2,p 0x54a41c89e314814a3122082),(2,p 0x52103cd14a40e1882),(1,p 0xd14a50a1082)] [])
theorem t51956_ok : checkTreeNode 11 72 9 [1,0,4,6,0,0,7,0,2,3] [8] [] t51956 = true := by
  decide +kernel
def t51955 : CertTree := (.conflictDup 2 4 7 9)
theorem t51955_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,0,8,2,3] [] [] t51955 = true := by
  decide +kernel
def t51954 : CertTree := (.branch false t86439 [(1,t86440),(4,t86441),(7,t86442)])
theorem t51954_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,8,0,2,3] [] [] t51954 = true := by
  dsimp only [t51954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86439_ok,t86440_ok,t86441_ok,t86442_ok]
  decide +kernel
def t51953 : CertTree := (.branch false t86435 [(1,t86436),(6,t86437),(7,t86438)])
theorem t51953_ok : checkTreeNode 11 72 9 [1,0,4,6,8,7,0,0,2,3] [] [] t51953 = true := by
  dsimp only [t51953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86435_ok,t86436_ok,t86437_ok,t86438_ok]
  decide +kernel
def t51952 : CertTree := (.advance 0 2 t86434)
theorem t51952_ok : checkTreeNode 11 72 9 [1,8,4,6,0,7,0,0,2,3] [] [] t51952 = true := by
  dsimp only [t51952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86434_ok]
  decide +kernel
def t51951 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t51951_ok : checkTreeNode 11 72 9 [1,0,4,6,0,7,0,0,2,3] [8] [] t51951 = true := by
  decide +kernel
def t51950 : CertTree := (.conflictDup 3 5 7 10)
theorem t51950_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,0,8,2,3] [] [] t51950 = true := by
  decide +kernel
def t51949 : CertTree := (.branch false t86430 [(1,t86431),(5,t86432),(7,t86433)])
theorem t51949_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,8,0,2,3] [] [] t51949 = true := by
  dsimp only [t51949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86430_ok,t86431_ok,t86432_ok,t86433_ok]
  decide +kernel
def t51948 : CertTree := (.branch false t86426 [(1,t86427),(6,t86428),(7,t86429)])
theorem t51948_ok : checkTreeNode 11 72 9 [1,0,4,6,7,8,0,0,2,3] [] [] t51948 = true := by
  dsimp only [t51948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86426_ok,t86427_ok,t86428_ok,t86429_ok]
  decide +kernel
def t51947 : CertTree := (.conflictDup 0 3 3 5)
theorem t51947_ok : checkTreeNode 11 72 9 [1,8,4,6,7,0,0,0,2,3] [] [] t51947 = true := by
  decide +kernel
def t51946 : CertTree := (.dual 30 [(1,p 0x555548314398818c3162882),(2,p 0x2aaa2398a18c4122082),(2,p 0x153cf18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t51946_ok : checkTreeNode 11 72 9 [1,0,4,6,7,0,0,0,2,3] [8] [] t51946 = true := by
  decide +kernel
def t51654 : CertTree := (.branch false t86064 [(2,t86065),(3,t86066),(4,t86067),(7,t86068)])
theorem t51654_ok : checkTreeNode 11 72 9 [1,4,0,0,0,7,3,0,2,6] [] [] t51654 = true := by
  dsimp only [t51654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86064_ok,t86065_ok,t86066_ok,t86067_ok,t86068_ok]
  decide +kernel
def t51653 : CertTree := (.branch false t86059 [(2,t86060),(3,t86061),(5,t86062),(7,t86063)])
theorem t51653_ok : checkTreeNode 11 72 9 [1,4,0,0,7,0,3,0,2,6] [] [] t51653 = true := by
  dsimp only [t51653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86059_ok,t86060_ok,t86061_ok,t86062_ok,t86063_ok]
  decide +kernel
def t51652 : CertTree := (.branch false t86054 [(2,t86055),(4,t86056),(5,t86057),(7,t86058)])
theorem t51652_ok : checkTreeNode 11 72 9 [1,4,0,7,0,0,3,0,2,6] [] [] t51652 = true := by
  dsimp only [t51652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86054_ok,t86055_ok,t86056_ok,t86057_ok,t86058_ok]
  decide +kernel
def t51651 : CertTree := (.branch false t86049 [(3,t86050),(4,t86051),(5,t86052),(7,t86053)])
theorem t51651_ok : checkTreeNode 11 72 9 [1,4,7,0,0,0,3,0,2,6] [] [] t51651 = true := by
  dsimp only [t51651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86049_ok,t86050_ok,t86051_ok,t86052_ok,t86053_ok]
  decide +kernel
def t26685 : CertTree := (.branch false t51961 [(1,t51962),(4,t51963),(5,t51964),(6,t51965)])
theorem t26685_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,0,7,2,3] [] [] t26685 = true := by
  dsimp only [t26685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51961_ok,t51962_ok,t51963_ok,t51964_ok,t51965_ok]
  decide +kernel
def t26684 : CertTree := (.branch false t51956 [(1,t51957),(4,t51958),(5,t51959),(7,t51960)])
theorem t26684_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,7,0,2,3] [] [] t26684 = true := by
  dsimp only [t26684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51956_ok,t51957_ok,t51958_ok,t51959_ok,t51960_ok]
  decide +kernel
def t26683 : CertTree := (.branch false t51951 [(1,t51952),(4,t51953),(6,t51954),(7,t51955)])
theorem t26683_ok : checkTreeNode 11 72 8 [1,0,4,6,0,7,0,0,2,3] [] [] t26683 = true := by
  dsimp only [t26683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51951_ok,t51952_ok,t51953_ok,t51954_ok,t51955_ok]
  decide +kernel
def t26682 : CertTree := (.branch false t51946 [(1,t51947),(5,t51948),(6,t51949),(7,t51950)])
theorem t26682_ok : checkTreeNode 11 72 8 [1,0,4,6,7,0,0,0,2,3] [] [] t26682 = true := by
  dsimp only [t26682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51946_ok,t51947_ok,t51948_ok,t51949_ok,t51950_ok]
  decide +kernel
def t26681 : CertTree := (.dual 10000 [(667,p 0x154cf3452902946),(666,p 0xa9e79a2948),(667,p 0xa9e6962948),(1333,p 0x2679a294a),(2667,p 0x79a294a),(1333,p 0x1e318c)] [])
theorem t26681_ok : checkTreeNode 11 72 8 [1,7,4,6,0,0,0,0,2,3] [] [] t26681 = true := by
  decide +kernel
def t26680 : CertTree := (.dual 30 [(1,p 0xaaaaa2394818a3162882),(2,p 0xaaa89e314814a3122082),(2,p 0x54f3cd14a40e1882),(1,p 0x3cd14a50a1082)] [])
theorem t26680_ok : checkTreeNode 11 72 8 [1,0,4,6,0,0,0,0,2,3] [7] [] t26680 = true := by
  decide +kernel
def t26487 : CertTree := (.dual 10000 [(3333,p 0x112cb1c318818c2),(3334,p 0x162108)] [])
theorem t26487_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,3,7,2,6] [] [] t26487 = true := by
  decide +kernel
def t26486 : CertTree := (.advance 8 10 t51654)
theorem t26486_ok : checkTreeNode 11 72 8 [1,4,0,0,0,7,3,0,2,6] [] [] t26486 = true := by
  dsimp only [t26486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51654_ok]
  decide +kernel
def t26485 : CertTree := (.advance 8 10 t51653)
theorem t26485_ok : checkTreeNode 11 72 8 [1,4,0,0,7,0,3,0,2,6] [] [] t26485 = true := by
  dsimp only [t26485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51653_ok]
  decide +kernel
def t26484 : CertTree := (.advance 8 10 t51652)
theorem t26484_ok : checkTreeNode 11 72 8 [1,4,0,7,0,0,3,0,2,6] [] [] t26484 = true := by
  dsimp only [t26484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51652_ok]
  decide +kernel
def t26483 : CertTree := (.advance 8 10 t51651)
theorem t26483_ok : checkTreeNode 11 72 8 [1,4,7,0,0,0,3,0,2,6] [] [] t26483 = true := by
  dsimp only [t26483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51651_ok]
  decide +kernel
def t26482 : CertTree := (.dual 30 [(1,p 0xa94839544f34518828c2),(2,p 0xa9483913cd2c418820c2),(2,p 0x14840f34b1c318818c2),(1,p 0x6962108)] [])
theorem t26482_ok : checkTreeNode 11 72 8 [1,4,0,0,0,0,3,0,2,6] [7] [] t26482 = true := by
  decide +kernel
def t11017 : CertTree := (.branch false t26680 [(1,t26681),(4,t26682),(5,t26683),(6,t26684),(7,t26685)])
theorem t11017_ok : checkTreeNode 11 72 7 [1,0,4,6,0,0,0,0,2,3] [] [] t11017 = true := by
  dsimp only [t11017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26680_ok,t26681_ok,t26682_ok,t26683_ok,t26684_ok,t26685_ok]
  decide +kernel
def t11016 : CertTree := (.dual 2 [(1,p 0x99e6962108),(1,p 0x1e6962108)] [])
theorem t11016_ok : checkTreeNode 11 72 7 [1,6,4,0,0,0,0,0,2,3] [] [] t11016 = true := by
  decide +kernel
def t11015 : CertTree := (.dual 10001 [(1250,p 0x155513cd1483122082),(417,p 0x54f3cd14840e1882),(416,p 0xf34b10840a1082)] [])
theorem t11015_ok : checkTreeNode 11 72 7 [1,0,4,0,0,0,0,0,2,3] [6] [] t11015 = true := by
  decide +kernel
def t10899 : CertTree := (.branch false t26482 [(2,t26483),(3,t26484),(4,t26485),(5,t26486),(7,t26487)])
theorem t10899_ok : checkTreeNode 11 72 7 [1,4,0,0,0,0,3,0,2,6] [] [] t10899 = true := by
  dsimp only [t10899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26482_ok,t26483_ok,t26484_ok,t26485_ok,t26486_ok,t26487_ok]
  decide +kernel
end Pure11L72
